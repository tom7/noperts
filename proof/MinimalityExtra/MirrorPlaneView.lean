module

public import MinimalityExtra
public import MinimalityExtra.EdgeShadow
public import MinimalityExtra.QuadrilateralTwoSides
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Views in a mirror plane

Proof of `ViewInAMirrorPlaneIsLocallyRupert`: Look at a solid with a mirror along a direction in the mirror plane. If the depth increases along one half of
the outline, from the axis to the axis, then the solid is locally Rupert.

* `isLocallyRupert_of_climbs` is the general fact and needs no mirror: The depth increases on the right side of the outline and decreases on the left side. Equal
  depths on different sides are allowed. The sides are given by their outer normals, and a side that is perpendicular to the axis may have a vertex on the axis.
* `climbs_of_mirror`: With a mirror it is enough to look at one half.

The proof looks at a second view next to the first one, in general position. It has the same strict inequalities. `Scene.no_two` says that its outline has only
one peak. It uses only the coordinates on the screen and the depths.
-/

@[expose] public section

namespace MinimalityExtra.MirrorPlaneView

open scoped RealInnerProductSpace
open Minimality Minimality.EdgeShadow

/-! ## The outline in screen coordinates

`X`, `Y` are screen coordinates, and `D` is the depth, at a view. `X'`, `Y'`, `D'` are those at a second view, close to the first. -/

/-- The orientation of the images of `p`, `q`, `v`. -/
def tw (X Y : ℝ³ → ℝ) (p q v : ℝ³) : ℝ := (X q - X p) * (Y v - Y p) - (Y q - Y p) * (X v - X p)

/-- `p q` is a side of the outline, and all other points are strictly to the left of it. -/
def Side (V : Finset ℝ³) (X Y : ℝ³ → ℝ) (p q : ℝ³) : Prop :=
  p ∈ V ∧ q ∈ V ∧ p ≠ q ∧ ∀ v ∈ V, v ≠ p → v ≠ q → 0 < tw X Y p q v

/-- The points `p` and `q` are farthest in the direction `(α, β)`. -/
def Far (V : Finset ℝ³) (X Y : ℝ³ → ℝ) (α β : ℝ) (p q : ℝ³) : Prop :=
  ∀ v ∈ V, α * X v + β * Y v ≤ α * X p + β * Y p ∧ α * X v + β * Y v ≤ α * X q + β * Y q

/-- **The hypotheses.** Go around the outline of the first view counterclockwise. The depth increases on the right side and decreases on the
left side (`up`, `down`). On a side that is perpendicular to the axis `X = 0` this is so for each half. The second view is
in general position (`inj`), and all strict inequalities of the first view hold (`near`). -/
structure Scene (V : Finset ℝ³) (X Y D X' Y' D' : ℝ³ → ℝ) (c : ℝ) : Prop where
  hc : 0 < c
  up : ∀ α β, α ≠ 0 ∨ β ≠ 0 → ∀ p ∈ V, ∀ q ∈ V, p ≠ q → Far V X Y α β p q →
    0 ≤ α * (Y q - Y p) - c * β * (X q - X p) → 0 < α ∨ α = 0 ∧ 0 ≤ X p ∧ 0 ≤ X q → D p < D q
  down : ∀ α β, α ≠ 0 ∨ β ≠ 0 → ∀ p ∈ V, ∀ q ∈ V, p ≠ q → Far V X Y α β p q →
    0 ≤ α * (Y q - Y p) - c * β * (X q - X p) → α < 0 ∨ α = 0 ∧ X p ≤ 0 ∧ X q ≤ 0 → D q < D p
  wide : ∀ p ∈ V, ∀ a b : ℝ, (∀ v ∈ V, a * (X v - X p) + b * (Y v - Y p) = 0) → a = 0 ∧ b = 0
  third : ∀ p q : ℝ³, ∃ v ∈ V, v ≠ p ∧ v ≠ q
  nearX : ∀ p ∈ V, ∀ q ∈ V, X p < X q → X' p < X' q
  nearD : ∀ p ∈ V, ∀ q ∈ V, D p < D q → D' p < D' q
  near : ∀ p ∈ V, ∀ q ∈ V, ∀ v ∈ V, 0 < tw X' Y' p q v → 0 ≤ tw X Y p q v
  same : ∀ p ∈ V, ∀ q ∈ V, ∀ v ∈ V, X p = X q → Y p = Y q → X q = X v → Y q = Y v → tw X' Y' p q v = 0
  inj : ∀ p ∈ V, ∀ q ∈ V, D' p = D' q → p = q

section
variable {V : Finset ℝ³} {X Y D X' Y' D' : ℝ³ → ℝ} {c : ℝ} {p q x y z t s r : ℝ³}

theorem tw_flip (X Y : ℝ³ → ℝ) (p q v : ℝ³) : tw (fun v => -X v) Y q p v = tw X Y p q v := by
  simp only [tw]; ring

theorem Side.flip (h : Side V X Y p q) : Side V (fun v => -X v) Y q p :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun v hv h1 h2 => by rw [tw_flip]; exact h.2.2.2 v hv h2 h1⟩

/-- The scene in a mirror. -/
theorem Scene.flip (h : Scene V X Y D X' Y' D' c) :
    Scene V (fun v => -X v) Y D (fun v => -X' v) Y' D' c where
  hc := h.hc
  up α β h0 p hp q hq hpq hf hd hs := by
    refine h.down (-α) β (h0.imp neg_ne_zero.2 id) q hq p hp hpq.symm (fun v hv => ?_) (by linarith) ?_
    · have := hf v hv; constructor <;> linarith [this.1, this.2]
    · rcases hs with hs | ⟨h1, h2, h3⟩
      · left; linarith
      · right; refine ⟨by linarith, by linarith, by linarith⟩
  down α β h0 p hp q hq hpq hf hd hs := by
    refine h.up (-α) β (h0.imp neg_ne_zero.2 id) q hq p hp hpq.symm (fun v hv => ?_) (by linarith) ?_
    · have := hf v hv; constructor <;> linarith [this.1, this.2]
    · rcases hs with hs | ⟨h1, h2, h3⟩
      · left; linarith
      · right; refine ⟨by linarith, by linarith, by linarith⟩
  wide p hp a b hab := by
    have := h.wide p hp (-a) b fun v hv => by linarith [hab v hv]
    exact ⟨by linarith [this.1], this.2⟩
  third := h.third
  nearX p hp q hq hpq := by linarith [h.nearX q hq p hp (by linarith)]
  nearD := h.nearD
  near p hp q hq v hv h0 := by
    rw [tw_flip] at h0 ⊢; exact h.near q hq p hp v hv h0
  same p hp q hq v hv h1 h2 h3 h4 := by
    rw [tw_flip]; exact h.same q hq p hp v hv (by linarith) h2.symm (by linarith) (by linarith)
  inj := h.inj

/-- Two points of the outline do not have the same image. -/
theorem Scene.apart (h : Scene V X Y D X' Y' D' c) {α β : ℝ} (h0 : α ≠ 0 ∨ β ≠ 0) (hp : p ∈ V) (hq : q ∈ V)
    (hpq : p ≠ q) (hf : Far V X Y α β p q) (h1 : X p = X q) (h2 : Y p = Y q) : False := by
  have hf' : Far V X Y α β q p := fun v hv => (hf v hv).symm
  have e1 : 0 ≤ α * (Y q - Y p) - c * β * (X q - X p) := by rw [h1, h2]; simp
  have e2 : 0 ≤ α * (Y p - Y q) - c * β * (X p - X q) := by rw [h1, h2]; simp
  have key : (0 < α ∨ α = 0 ∧ 0 ≤ X p ∧ 0 ≤ X q) ∨ (α < 0 ∨ α = 0 ∧ X p ≤ 0 ∧ X q ≤ 0) := by
    rcases lt_trichotomy α 0 with a | a | a
    · exact Or.inr (Or.inl a)
    · rcases le_total 0 (X p) with b | b
      · exact Or.inl (Or.inr ⟨a, b, h1 ▸ b⟩)
      · exact Or.inr (Or.inr ⟨a, b, h1 ▸ b⟩)
    · exact Or.inl (Or.inl a)
  rcases key with k | k
  · have a1 := h.up α β h0 p hp q hq hpq hf e1 k
    have a2 := h.up α β h0 q hq p hp hpq.symm hf' e2 (k.imp id fun k => ⟨k.1, k.2.2, k.2.1⟩)
    linarith
  · have a1 := h.down α β h0 p hp q hq hpq hf e1 k
    have a2 := h.down α β h0 q hq p hp hpq.symm hf' e2 (k.imp id fun k => ⟨k.1, k.2.2, k.2.1⟩)
    linarith

/-- The direction perpendicular to a side. -/
theorem far_of_side (hl : ∀ v ∈ V, 0 ≤ tw X Y p q v) : Far V X Y (Y q - Y p) (-(X q - X p)) p q := by
  intro v hv
  have := hl v hv
  simp only [tw] at this
  constructor <;> linarith only [this]

theorem Scene.edge (h : Scene V X Y D X' Y' D' c) (hp : p ∈ V) (hq : q ∈ V) (hne : ¬ (X p = X q ∧ Y p = Y q))
    (hl : ∀ v ∈ V, 0 ≤ tw X Y p q v) :
    (Y p < Y q ∨ Y p = Y q ∧ 0 ≤ X p ∧ 0 ≤ X q → D p < D q) ∧
      (Y q < Y p ∨ Y p = Y q ∧ X p ≤ 0 ∧ X q ≤ 0 → D q < D p) := by
  have hpq : p ≠ q := by rintro rfl; exact hne ⟨rfl, rfl⟩
  have h0 : Y q - Y p ≠ 0 ∨ -(X q - X p) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne ⟨by linarith [hcon.2], by linarith [hcon.1]⟩
  have hd : 0 ≤ (Y q - Y p) * (Y q - Y p) - c * -(X q - X p) * (X q - X p) := by
    linarith only [mul_self_nonneg (Y q - Y p), mul_nonneg h.hc.le (mul_self_nonneg (X q - X p))]
  refine ⟨fun k => h.up _ _ h0 p hp q hq hpq (far_of_side hl) hd ?_,
    fun k => h.down _ _ h0 p hp q hq hpq (far_of_side hl) hd ?_⟩
  · exact k.imp sub_pos.2 fun k => ⟨by linarith [k.1], k.2⟩
  · exact k.imp sub_neg.2 fun k => ⟨by linarith [k.1], k.2⟩

theorem Scene.left (h : Scene V X Y D X' Y' D' c) (hs : Side V X' Y' p q) : ∀ v ∈ V, 0 ≤ tw X Y p q v := by
  intro v hv
  by_cases h1 : v = p
  · subst h1; simp [tw]
  by_cases h2 : v = q
  · subst h2; simp only [tw]; apply le_of_eq; ring
  exact h.near p hs.1 q hs.2.1 v hv (hs.2.2.2 v hv h1 h2)

/-- The ends of a side have different images. -/
theorem Scene.next (h : Scene V X Y D X' Y' D' c) (h1 : Side V X' Y' x y) (h2 : Side V X' Y' y z) :
    ¬ (X y = X z ∧ Y y = Y z) := by
  rintro ⟨e1, e2⟩
  have hxz : x ≠ z := by
    rintro rfl
    obtain ⟨v, hv, v1, v2⟩ := h.third x y
    have a1 := h1.2.2.2 v hv v1 v2
    have a2 := h2.2.2.2 v hv v2 v1
    simp only [tw] at a1 a2
    linarith
  by_cases e : X x = X y ∧ Y x = Y y
  · have a := h1.2.2.2 z h2.2.1 hxz.symm h2.2.2.1.symm
    rw [h.same x h1.1 y h1.2.1 z h2.2.1 e.1 e.2 e1 e2] at a
    exact lt_irrefl _ a
  · have hf := far_of_side (h.left h1)
    refine h.apart (α := Y y - Y x) (β := -(X y - X x)) ?_ h2.1 h2.2.1 h2.2.2.1 (fun v hv => ⟨(hf v hv).2, ?_⟩) e1 e2
    · by_contra hcon
      push Not at hcon
      exact e ⟨by linarith [hcon.2], by linarith [hcon.1]⟩
    · rw [← e1, ← e2]; exact (hf v hv).2

theorem Scene.prev (h : Scene V X Y D X' Y' D' c) (h1 : Side V X' Y' x y) (h2 : Side V X' Y' y z) :
    ¬ (X x = X y ∧ Y x = Y y) := by
  rintro ⟨e1, e2⟩
  exact h.flip.next h2.flip h1.flip ⟨by linarith, e2.symm⟩

/-- **A peak of the second outline is at the top of the first one.** -/
theorem Scene.top (h : Scene V X Y D X' Y' D' c) (h1 : Side V X' Y' x y) (h2 : Side V X' Y' y z)
    (hx : D' x ≤ D' y) (hz : D' z ≤ D' y) : ∀ v ∈ V, Y v ≤ Y y := by
  have hy := h1.2.1
  have dx : D x ≤ D y := not_lt.1 fun g => absurd (h.nearD y hy x h1.1 g) (not_lt.2 hx)
  have dz : D z ≤ D y := not_lt.1 fun g => absurd (h.nearD y hy z h2.2.1 g) (not_lt.2 hz)
  have n1 := h.prev h1 h2
  have n2 := h.next h1 h2
  have l1 := h.left h1
  have l2 := h.left h2
  have e1 := h.edge h1.1 hy n1 l1
  have e2 := h.edge hy h2.2.1 n2 l2
  have a0 : Y x ≤ Y y := not_lt.1 fun g => absurd (e1.2 (Or.inl g)) (not_lt.2 dx)
  have b0 : Y z ≤ Y y := not_lt.1 fun g => absurd (e2.1 (Or.inl g)) (not_lt.2 dz)
  have wide := h.wide y hy
  obtain ⟨a, ha⟩ : ∃ a, a = Y y - Y x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Y y - Y z := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = X y - X x := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X z - X y := ⟨_, rfl⟩
  have k1 : ∀ v ∈ V, 0 ≤ P * (Y v - Y y) - a * (X v - X y) := by
    intro v hv; have := l1 v hv; simp only [tw] at this; rw [hP, ha]; linarith
  have k2 : ∀ v ∈ V, 0 ≤ Z * (Y v - Y y) + b * (X v - X y) := by
    intro v hv; have := l2 v hv; simp only [tw] at this; rw [hZ, hb]; linarith
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have k3 : a * Z + b * P ≤ 0 := by have := k2 x h1.1; rw [hP, ha] at *; linarith
  rcases k3.lt_or_eq with k3 | k3
  · intro v hv
    by_contra hcon
    push Not at hcon
    have := mul_neg_of_neg_of_pos k3 (sub_pos.2 hcon)
    linarith only [this, mul_nonneg hb0 (k1 v hv), mul_nonneg ha0 (k2 v hv)]
  have flat : (∀ v ∈ V, Y v - Y y = 0) → False := fun g => by
    have := (wide 0 1 fun v hv => by rw [g v hv]; ring).2
    exact one_ne_zero this
  rcases ha0.eq_or_lt with a1 | a1
  · rcases hb0.eq_or_lt with b1 | b1
    · -- a side perpendicular to the axis
      rw [← a1] at k1
      rw [← b1] at k2
      have Z0 : Z ≠ 0 := fun g => n2 ⟨by linarith, by linarith⟩
      have P0 : P ≠ 0 := fun g => n1 ⟨by linarith, by linarith⟩
      rcases lt_or_gt_of_ne Z0 with g | g
      · intro v hv
        by_contra hcon
        push Not at hcon
        linarith only [k2 v hv, mul_neg_of_neg_of_pos g (sub_pos.2 hcon)]
      · exfalso
        have pos : ∀ v ∈ V, 0 ≤ Y v - Y y := fun v hv => by
          have := k2 v hv; rw [zero_mul, add_zero] at this; exact nonneg_of_mul_nonneg_right this g
        have xy : X y < 0 := by
          by_contra hcon
          push Not at hcon
          exact absurd (e2.1 (Or.inr ⟨by linarith, hcon, by linarith⟩)) (not_lt.2 dz)
        rcases lt_or_gt_of_ne P0 with g' | g'
        · refine flat fun v hv => le_antisymm ?_ (pos v hv)
          have := k1 v hv
          by_contra hcon
          push Not at hcon
          linarith only [this, mul_neg_of_neg_of_pos g' hcon]
        · exact absurd (e1.2 (Or.inr ⟨by linarith, by linarith, xy.le⟩)) (not_lt.2 dx)
    · exfalso
      rw [← a1, zero_mul, zero_add] at k3
      have : P = 0 := (mul_eq_zero.1 k3).resolve_left b1.ne'
      exact n1 ⟨by linarith, by linarith⟩
  · rcases hb0.eq_or_lt with b1 | b1
    · exfalso
      rw [← b1, zero_mul, add_zero] at k3
      have : Z = 0 := (mul_eq_zero.1 k3).resolve_left a1.ne'
      exact n2 ⟨by linarith, by linarith⟩
    · exfalso
      have g := wide (-a) P fun v hv => by
        have c1 := mul_nonneg hb0 (k1 v hv)
        have c2 := mul_nonneg ha0 (k2 v hv)
        have c3 : b * (P * (Y v - Y y) - a * (X v - X y)) + a * (Z * (Y v - Y y) + b * (X v - X y)) = 0 := by
          linear_combination (Y v - Y y) * k3
        have c4 : b * (P * (Y v - Y y) - a * (X v - X y)) = 0 := by linarith
        linarith [(mul_eq_zero.1 c4).resolve_left b1.ne']
      linarith [g.1]

/-- Two points at the top with the same image are equal. -/
theorem Scene.top_eq (h : Scene V X Y D X' Y' D' c) (hp : p ∈ V) (hq : q ∈ V) (tp : ∀ v ∈ V, Y v ≤ Y p)
    (tq : ∀ v ∈ V, Y v ≤ Y q) (e : X p = X q) : p = q := by
  by_contra hne
  refine h.apart (α := 0) (β := 1) (Or.inr one_ne_zero) hp hq hne (fun v hv => ⟨?_, ?_⟩) e
    (le_antisymm (tq p hp) (tp q hq))
  · linarith [tp v hv]
  · linarith [tq v hv]

/-- The side after `y` goes to the left along the top, if there is a top point on the left of `y`. -/
theorem Scene.next_top (h : Scene V X Y D X' Y' D' c) (h1 : Side V X' Y' x y) (h2 : Side V X' Y' y z)
    (ty : ∀ v ∈ V, Y v ≤ Y y) (ht : t ∈ V) (e : Y t = Y y) (htx : X t < X y) : Y z = Y y ∧ X z < X y := by
  have hy := h1.2.1
  have a := h.left h2 t ht
  simp only [tw] at a
  rw [e, sub_self, mul_zero, zero_sub] at a
  have b : Y z = Y y := by
    refine le_antisymm (ty z h2.2.1) (not_lt.1 fun g => ?_)
    linarith only [a, mul_pos_of_neg_of_neg (sub_neg.2 g) (sub_neg.2 htx)]
  refine ⟨b, ?_⟩
  by_contra hcon
  push Not at hcon
  have g : X y < X z := lt_of_le_of_ne hcon fun g => h.next h1 h2 ⟨g, b.symm⟩
  refine one_ne_zero (h.wide y hy 0 1 fun v hv => ?_).2
  have a := h.left h2 v hv
  simp only [tw] at a
  rw [b, sub_self, zero_mul, sub_zero] at a
  have := nonneg_of_mul_nonneg_right a (sub_pos.2 g)
  linarith [ty v hv]

theorem Scene.no_two_aux (h : Scene V X Y D X' Y' D' c) (h1 : Side V X' Y' x y) (h2 : Side V X' Y' y z)
    (h3 : Side V X' Y' s t) (h4 : Side V X' Y' t r) (hz : D' z ≤ D' y) (hyt : D' y ≤ D' t)
    (ty : ∀ v ∈ V, Y v ≤ Y y) (tt : ∀ v ∈ V, Y v ≤ Y t) (htx : X t < X y) : False := by
  have hy := h1.2.1
  have ht := h3.2.1
  have hzV := h2.2.1
  have e : Y t = Y y := le_antisymm (ty t ht) (tt y hy)
  have dz : D z ≤ D y := not_lt.1 fun g => absurd (h.nearD y hy z hzV g) (not_lt.2 hz)
  have dt : D y ≤ D t := not_lt.1 fun g => absurd (h.nearD t ht y hy g) (not_lt.2 hyt)
  obtain ⟨z1, z2⟩ := h.next_top h1 h2 ty ht e htx
  have xz : X z < 0 := by
    by_contra hcon
    push Not at hcon
    exact absurd ((h.edge hy hzV (h.next h1 h2) (h.left h2)).1 (Or.inr ⟨z1.symm, by linarith, hcon⟩)) (not_lt.2 dz)
  have leftward : ∀ p q, Y p = Y y → Y q = Y y → X q < X p → ∀ v ∈ V, 0 ≤ tw X Y p q v := by
    intro p q hp hq hpq v hv
    simp only [tw]
    rw [hp, hq, sub_self, zero_mul, sub_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [ty v hv])
  rcases lt_trichotomy (X t) (X z) with g | g | g
  · have := (h.edge hzV ht (fun k => g.ne' k.1) (leftward z t z1 e g)).2 (Or.inr ⟨by linarith, xz.le, by linarith⟩)
    linarith
  · have : t = z := h.top_eq ht hzV tt (fun v hv => z1 ▸ ty v hv) g
    subst this
    have := h.inj y hy t ht (le_antisymm hyt hz)
    subst this
    exact lt_irrefl _ htx
  · obtain ⟨r1, r2⟩ := h.next_top h3 h4 tt hzV (by linarith) g
    have p1 := h.nearX z hzV t ht g
    have p2 := h.nearX t ht y hy htx
    have p3 := h.nearX r h4.2.1 t ht r2
    have q1 := h2.2.2.2 t ht (by rintro rfl; exact lt_irrefl _ htx) (by rintro rfl; exact lt_irrefl _ g)
    have q2 := h4.2.2.2 y hy (by rintro rfl; exact lt_irrefl _ htx) (by rintro rfl; linarith)
    have q3 : 0 ≤ tw X' Y' t r z := by
      by_cases k : z = r
      · rw [k]; apply le_of_eq; simp only [tw]; ring
      · exact (h4.2.2.2 z hzV (by rintro rfl; exact lt_irrefl _ g) k).le
    have id : (X' t - X' z) * tw X' Y' t r y + (X' y - X' t) * tw X' Y' t r z =
        (X' r - X' t) * tw X' Y' y z t := by simp only [tw]; ring
    have := mul_pos (sub_pos.2 p1) q2
    have := mul_nonneg (sub_pos.2 p2).le q3
    have := mul_neg_of_neg_of_pos (sub_neg.2 p3) q1
    linarith

/-- **The second outline has only one peak.** -/
theorem Scene.no_two (h : Scene V X Y D X' Y' D' c) (h1 : Side V X' Y' x y) (h2 : Side V X' Y' y z)
    (h3 : Side V X' Y' s t) (h4 : Side V X' Y' t r) (hx : D' x ≤ D' y) (hz : D' z ≤ D' y) (hs : D' s ≤ D' t)
    (hr : D' r ≤ D' t) : y = t := by
  wlog hyt : D' y ≤ D' t generalizing x y z s t r
  · exact (this h3 h4 h1 h2 hs hr hx hz (le_of_not_ge hyt)).symm
  have ty := h.top h1 h2 hx hz
  have tt := h.top h3 h4 hs hr
  rcases lt_trichotomy (X t) (X y) with g | g | g
  · exact (h.no_two_aux h1 h2 h3 h4 hz hyt ty tt g).elim
  · exact h.top_eq h1.2.1 h3.2.1 ty tt g.symm
  · exact (h.flip.no_two_aux h2.flip h1.flip h4.flip h3.flip hx hyt ty tt (neg_lt_neg g)).elim

end

/-! ## Vectors -/

theorem in3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

macro "vec" : tactic => `(tactic| simp only [det3_expand, in3, cross_apply_zero, cross_apply_one, cross_apply_two,
  PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul])

/-- The orientation in screen coordinates. -/
theorem tw_inner {a w : ℝ³} (h : ⟪a, w⟫ = 0) (p q v : ℝ³) :
    tw (fun x => ⟪a, x⟫) (fun x => ⟪Minimality.cross w a, x⟫) p q v = ⟪a, a⟫ * Minimality.det3 (q - p) (v - p) w := by
  have e : tw (fun x => ⟪a, x⟫) (fun x => ⟪Minimality.cross w a, x⟫) p q v =
      ⟪a, a⟫ * Minimality.det3 (q - p) (v - p) w - ⟪a, w⟫ * Minimality.det3 (q - p) (v - p) a := by
    simp only [tw]; vec; ring
  rw [e, h, zero_mul, sub_zero]

theorem tw_const (o a b : ℝ³) (p q v : ℝ³) :
    tw (fun x => ⟪a, x - o⟫) (fun x => ⟪b, x⟫) p q v = tw (fun x => ⟪a, x⟫) (fun x => ⟪b, x⟫) p q v := by
  simp only [tw, inner_sub_right]; ring

/-- A vector is determined by its products with three perpendicular vectors. -/
theorem eq_zero_of_perp {n w d : ℝ³} (hn : n ≠ 0) (hw : w ≠ 0) (h : ⟪n, w⟫ = 0) (h1 : ⟪n, d⟫ = 0)
    (h2 : ⟪Minimality.cross w n, d⟫ = 0) (h3 : ⟪w, d⟫ = 0) : d = 0 := by
  have e : ⟪d, d⟫ * (⟪w, w⟫ * ⟪n, n⟫) = ⟪Minimality.cross w n, d⟫ ^ 2 + ⟪n, d⟫ ^ 2 * ⟪w, w⟫ + ⟪w, d⟫ ^ 2 * ⟪n, n⟫ +
      (⟪d, d⟫ * ⟪n, w⟫ - 2 * ⟪w, d⟫ * ⟪n, d⟫) * ⟪n, w⟫ := by vec; ring
  rw [h1, h2, h3, h] at e
  have : 0 < ⟪w, w⟫ * ⟪n, n⟫ := mul_pos (real_inner_self_pos.2 hw) (real_inner_self_pos.2 hn)
  refine inner_self_eq_zero.1 ((mul_eq_zero.1 (e.trans ?_)).resolve_right this.ne')
  ring

/-- Points with the same image differ by a multiple of the view direction. -/
theorem along {n w d : ℝ³} (hn : n ≠ 0) (hw : w ≠ 0) (h : ⟪n, w⟫ = 0) (h1 : ⟪n, d⟫ = 0)
    (h2 : ⟪Minimality.cross w n, d⟫ = 0) : ⟪w, w⟫ • d = ⟪w, d⟫ • w := by
  rw [← sub_eq_zero]
  refine eq_zero_of_perp hn hw h ?_ ?_ ?_
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, h1, h]; ring
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, h2]
    have : ⟪Minimality.cross w n, w⟫ = 0 := by vec; ring
    rw [this]; ring
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring

theorem det_zero_of_along {n w d e : ℝ³} (hn : n ≠ 0) (hw : w ≠ 0) (h : ⟪n, w⟫ = 0) (h1 : ⟪n, d⟫ = 0)
    (h2 : ⟪Minimality.cross w n, d⟫ = 0) (h3 : ⟪n, e⟫ = 0) (h4 : ⟪Minimality.cross w n, e⟫ = 0) (z : ℝ³) :
    Minimality.det3 d e z = 0 := by
  have a := along hn hw h h1 h2
  have b := along hn hw h h3 h4
  have c : Minimality.det3 (⟪w, w⟫ • d) (⟪w, w⟫ • e) z = ⟪w, w⟫ ^ 2 * Minimality.det3 d e z := by
    generalize ⟪w, w⟫ = k; vec; ring
  have c' : Minimality.det3 (⟪w, d⟫ • w) (⟪w, e⟫ • w) z = 0 := by
    generalize ⟪w, d⟫ = k; generalize ⟪w, e⟫ = l; vec; ring
  rw [a, b, c'] at c
  exact (mul_eq_zero.1 c.symm).resolve_left (pow_ne_zero 2 (real_inner_self_pos.2 hw).ne')

/-- No plane contains a solid. -/
theorem eq_zero_of_flat {V : Finset ℝ³} (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {m p : ℝ³}
    (h : ∀ v ∈ V, ⟪m, v - p⟫ = 0) : m = 0 := by
  obtain ⟨x, hx⟩ := hi
  have hull : ∀ y ∈ convexHull ℝ (V : Set ℝ³), ⟪m, y⟫ = ⟪m, p⟫ :=
    convexHull_min (fun v hv => by
      have := h v hv; rw [inner_sub_right, sub_eq_zero] at this; exact this)
      (convex_hyperplane (innerₛₗ ℝ m).isLinear _)
  have : ∀ᶠ t in nhds (0 : ℝ), x + t • m ∈ convexHull ℝ (V : Set ℝ³) := by
    have : Filter.Tendsto (fun t : ℝ => x + t • m) (nhds 0) (nhds (x + (0 : ℝ) • m)) :=
      (by fun_prop : Continuous fun t : ℝ => x + t • m).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 this
  have a := hull _ (H (show dist (ε / 2) 0 < ε by simp [abs_of_pos hε]; linarith))
  rw [inner_add_right, real_inner_smul_right, hull x (interior_subset hx)] at a
  have : ε / 2 * ⟪m, m⟫ = 0 := by linarith
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (half_pos hε).ne')

/-! ## The view next to `w` -/

/-- **The depth along the outline, in space.** `f` is the outer normal of a side of the outline seen along `w`, and `p`, `q` are two of its
points, in counterclockwise order. If `f` points to the side of `n` (`s = 1`) or to the other side (`s = -1`), or if `f` is
perpendicular to `n` and `p`, `q` are on this side of the plane through `o`, then the depth increases (`s = 1`) or decreases. -/
def Climbs (V : Finset ℝ³) (o n w : ℝ³) (s : ℝ) : Prop :=
  ∀ f : ℝ³, f ≠ 0 → ⟪f, w⟫ = 0 → ∀ p ∈ V, ∀ q ∈ V, p ≠ q → (∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, p⟫ ∧ ⟪f, v⟫ ≤ ⟪f, q⟫) →
    0 ≤ Minimality.det3 f (q - p) w →
    0 < s * ⟪f, n⟫ ∨ ⟪f, n⟫ = 0 ∧ 0 ≤ s * ⟪n, p - o⟫ ∧ 0 ≤ s * ⟪n, q - o⟫ → s * ⟪w, p⟫ < s * ⟪w, q⟫

section
variable {V : Finset ℝ³} {o n w : ℝ³}

theorem climbs_plane {s : ℝ} (hn : n ≠ 0) (hw : w ≠ 0) (h : ⟪n, w⟫ = 0) (hC : Climbs V o n w s) {α β : ℝ}
    (h0 : α ≠ 0 ∨ β ≠ 0) {p q : ℝ³} (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q)
    (hf : Far V (fun v => ⟪n, v - o⟫) (fun v => ⟪Minimality.cross w n, v⟫) α β p q)
    (hd : 0 ≤ α * (⟪Minimality.cross w n, q⟫ - ⟪Minimality.cross w n, p⟫) - ⟪w, w⟫ * β * (⟪n, q - o⟫ - ⟪n, p - o⟫))
    (hs : 0 < s * α ∨ α = 0 ∧ 0 ≤ s * ⟪n, p - o⟫ ∧ 0 ≤ s * ⟪n, q - o⟫) : s * ⟪w, p⟫ < s * ⟪w, q⟫ := by
  have nn := real_inner_self_pos.2 hn
  have ww := real_inner_self_pos.2 hw
  have un : ⟪Minimality.cross w n, n⟫ = 0 := by vec; ring
  have uw : ⟪Minimality.cross w n, w⟫ = 0 := by vec; ring
  have uu : ⟪Minimality.cross w n, Minimality.cross w n⟫ = ⟪w, w⟫ * ⟪n, n⟫ - ⟪n, w⟫ * ⟪n, w⟫ := by vec; ring
  rw [h, zero_mul, sub_zero] at uu
  have fn : ⟪α • n + β • Minimality.cross w n, n⟫ = α * ⟪n, n⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, un]; ring
  have fu : ⟪α • n + β • Minimality.cross w n, Minimality.cross w n⟫ = β * (⟪w, w⟫ * ⟪n, n⟫) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, uu, real_inner_comm, un]; ring
  refine hC (α • n + β • Minimality.cross w n) ?_ ?_ p hp q hq hpq (fun v hv => ?_) ?_ ?_
  · intro e
    rw [e, inner_zero_left] at fn fu
    rcases h0 with h0 | h0
    · exact h0 ((mul_eq_zero.1 fn.symm).resolve_right nn.ne')
    · exact h0 ((mul_eq_zero.1 fu.symm).resolve_right (mul_pos ww nn).ne')
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h, uw]; ring
  · have := hf v hv
    simp only [inner_add_left, real_inner_smul_left, inner_sub_right] at this ⊢
    constructor <;> linarith [this.1, this.2]
  · refine hd.trans_eq ?_
    have e : Minimality.det3 (α • n + β • Minimality.cross w n) (q - p) w =
        α * (⟪Minimality.cross w n, q⟫ - ⟪Minimality.cross w n, p⟫) - ⟪w, w⟫ * β * (⟪n, q⟫ - ⟪n, p⟫) +
          β * ⟪n, w⟫ * (⟪w, q⟫ - ⟪w, p⟫) := by vec; ring
    rw [e, h, inner_sub_right, inner_sub_right]; ring
  · rw [fn]
    refine hs.imp (fun k => ?_) fun k => ⟨by rw [k.1, zero_mul], k.2⟩
    rw [← mul_assoc]; exact mul_pos k nn

/-- **One peak next to `w`.** -/
theorem hasInwardMotion_of_climbs (hV : ConvexIndependent ℝ ((↑) : V → ℝ³))
    (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hn : n ≠ 0) (hw : w ≠ 0) (h : ⟪n, w⟫ = 0)
    (h1 : Climbs V o n w 1) (h2 : Climbs V o n w (-1)) : HasInwardMotion V := by
  classical
  have ww := real_inner_self_pos.2 hw
  have nn := real_inner_self_pos.2 hn
  have cr := cross_ne_zero_of_convexIndependent hV
  -- the solid is not flat
  have wide : ∀ p ∈ V, ∀ a b : ℝ, (∀ v ∈ V, a * (⟪n, v - o⟫ - ⟪n, p - o⟫) + b * (⟪Minimality.cross w n, v⟫ - ⟪Minimality.cross w n, p⟫) = 0) →
      a = 0 ∧ b = 0 := by
    intro p _ a b hab
    have m0 : a • n + b • Minimality.cross w n = 0 := eq_zero_of_flat hi (p := p) fun v hv => by
      have := hab v hv
      simp only [inner_add_left, real_inner_smul_left, inner_sub_right] at this ⊢
      linarith
    have un : ⟪Minimality.cross w n, n⟫ = 0 := by vec; ring
    have uu : ⟪Minimality.cross w n, Minimality.cross w n⟫ = ⟪w, w⟫ * ⟪n, n⟫ - ⟪n, w⟫ * ⟪n, w⟫ := by vec; ring
    rw [h, zero_mul, sub_zero] at uu
    have a0 := congrArg (fun x => ⟪x, n⟫) m0
    have b0 := congrArg (fun x => ⟪x, Minimality.cross w n⟫) m0
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, un, uu, mul_zero, add_zero] at a0 b0
    have a1 : a = 0 := (mul_eq_zero.1 a0).resolve_right nn.ne'
    rw [a1, zero_mul, zero_add] at b0
    exact ⟨a1, (mul_eq_zero.1 b0).resolve_right (mul_pos ww nn).ne'⟩
  obtain ⟨p₀, hp₀⟩ : V.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]; exact hi.mono interior_subset
  have third : ∀ p q : ℝ³, ∃ v ∈ V, v ≠ p ∧ v ≠ q := by
    intro p q
    by_contra hcon
    push Not at hcon
    have two : ∀ v ∈ V, v = p ∨ v = q := fun v hv => or_iff_not_imp_left.2 (hcon v hv)
    obtain ⟨m, hm, hmpq⟩ : ∃ m : ℝ³, m ≠ 0 ∧ ⟪m, q - p⟫ = 0 := by
      by_cases k : Minimality.cross n (q - p) = 0
      · by_cases k' : Minimality.cross w (q - p) = 0
        · refine ⟨n, hn, ?_⟩
          have e : ⟪n, q - p⟫ * ⟪w, w⟫ = ⟪w, q - p⟫ * ⟪n, w⟫ - ⟪Minimality.cross w (q - p), Minimality.cross w n⟫ + 2 * (⟪n, q - p⟫ * ⟪w, w⟫ - ⟪w, q - p⟫ * ⟪n, w⟫) := by
            vec; ring
          have e2 : ⟪Minimality.cross w (q - p), Minimality.cross w n⟫ = ⟪n, q - p⟫ * ⟪w, w⟫ - ⟪w, q - p⟫ * ⟪n, w⟫ := by vec; ring
          rw [k', inner_zero_left, h, mul_zero, sub_zero] at e2
          exact (mul_eq_zero.1 e2.symm).resolve_right ww.ne'
        · exact ⟨_, k', by vec; ring⟩
      · exact ⟨_, k, by vec; ring⟩
    refine hm (eq_zero_of_flat hi (p := p) fun v hv => ?_)
    rcases two v hv with rfl | rfl
    · rw [sub_self, inner_zero_right]
    · exact hmpq
  -- the second view
  set u := Minimality.cross w n with hu
  let M : Finset ℝ³ := ((V ×ˢ V).image fun t => t.2 - t.1) ∪ ((V ×ˢ V).image fun t => Minimality.cross (t.2 - t.1) u) ∪
    ((V ×ˢ V ×ˢ V).image fun t => Minimality.cross (t.2.1 - t.1) (t.2.2 - t.1))
  have M1 : ∀ p ∈ V, ∀ q ∈ V, q - p ∈ M := fun p hp q hq =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(p, q), by simp [hp, hq], rfl⟩))
  have M2 : ∀ p ∈ V, ∀ q ∈ V, Minimality.cross (q - p) u ∈ M := fun p hp q hq =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(p, q), by simp [hp, hq], rfl⟩))
  have M3 : ∀ p ∈ V, ∀ q ∈ V, ∀ v ∈ V, Minimality.cross (q - p) (v - p) ∈ M := fun p hp q hq v hv =>
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨(p, q, v), by simp [hp, hq, hv], rfl⟩)
  obtain ⟨w', near, gen⟩ := exists_generic_view M w 0
  have near' : ∀ c ∈ M, 0 < ⟪c, w⟫ → 0 < ⟪c, w'⟫ := fun c hc h0 => near c hc (Or.inl h0)
  have hgen : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → Minimality.det3 (y - x) (z - x) w' ≠ 0 :=
    fun x hx y hy z hz a b c => gen _ (M3 x hx y hy z hz) (cr x hx y hy z hz a b c)
  set a := Minimality.cross u w' with ha
  have aw : ⟪a, w'⟫ = 0 := by rw [ha]; vec; ring
  have nearX : ∀ p ∈ V, ∀ q ∈ V, ⟪n, p - o⟫ < ⟪n, q - o⟫ → ⟪a, p⟫ < ⟪a, q⟫ := by
    intro p hp q hq hpq
    have e : ⟪Minimality.cross (q - p) u, w⟫ = ⟪w, w⟫ * (⟪n, q - o⟫ - ⟪n, p - o⟫) - ⟪n, w⟫ * ⟪w, q - p⟫ := by
      rw [hu]; vec; ring
    have := near' _ (M2 p hp q hq) (by rw [e, h, zero_mul, sub_zero]; exact mul_pos ww (sub_pos.2 hpq))
    have e' : ⟪Minimality.cross (q - p) u, w'⟫ = ⟪a, q⟫ - ⟪a, p⟫ := by rw [ha]; vec; ring
    linarith
  have aa : 0 < ⟪a, a⟫ := by
    refine real_inner_self_pos.2 fun a0 => ?_
    refine one_ne_zero (wide p₀ hp₀ 1 0 fun v hv => ?_).1
    rcases lt_trichotomy ⟪n, v - o⟫ ⟪n, p₀ - o⟫ with g | g | g
    · have := nearX v hv p₀ hp₀ g; rw [a0] at this; simp at this
    · rw [g]; ring
    · have := nearX p₀ hp₀ v hv g; rw [a0] at this; simp at this
  have scene : Scene V (fun v => ⟪n, v - o⟫) (fun v => ⟪u, v⟫) (fun v => ⟪w, v⟫) (fun v => ⟪a, v⟫)
      (fun v => ⟪Minimality.cross w' a, v⟫) (fun v => ⟪w', v⟫) ⟪w, w⟫ :=
    { hc := ww
      up := fun α β h0 p hp q hq hpq hf hd hs => by
        have := climbs_plane hn hw h h1 h0 hp hq hpq hf hd (by simpa only [one_mul] using hs)
        simpa only [one_mul] using this
      down := fun α β h0 p hp q hq hpq hf hd hs => by
        have := climbs_plane hn hw h h2 h0 hp hq hpq hf hd
          (hs.imp (fun k => by linarith) fun k => ⟨k.1, by linarith [k.2.1], by linarith [k.2.2]⟩)
        linarith
      wide := wide
      third := third
      nearX := nearX
      nearD := fun p hp q hq hpq => by
        have := near' _ (M1 p hp q hq) (by rw [inner_sub_left, real_inner_comm, real_inner_comm w p]; exact sub_pos.2 hpq)
        rw [inner_sub_left, real_inner_comm, real_inner_comm w' p] at this
        exact sub_pos.1 this
      near := fun p hp q hq v hv h0 => by
        rw [tw_inner aw] at h0
        rw [tw_const, tw_inner h]
        refine mul_nonneg nn.le (not_lt.1 fun g => ?_)
        have k : 0 < ⟪Minimality.cross (v - p) (q - p), w⟫ := by
          change 0 < Minimality.det3 (v - p) (q - p) w
          rw [det3_swap]; linarith
        have k' : 0 < Minimality.det3 (v - p) (q - p) w' := near' _ (M3 p hp v hv q hq) k
        rw [det3_swap] at k'
        have := (mul_pos_iff_of_pos_left aa).1 h0
        linarith
      same := fun p hp q hq v hv e1 e2 e3 e4 => by
        have s1 : ⟪n, q - p⟫ = 0 := by simp only [inner_sub_right] at e1 ⊢; linarith
        have s2 : ⟪Minimality.cross w n, q - p⟫ = 0 := by rw [inner_sub_right, ← hu]; linarith
        have s3 : ⟪n, v - p⟫ = 0 := by simp only [inner_sub_right] at e1 e3 ⊢; linarith
        have s4 : ⟪Minimality.cross w n, v - p⟫ = 0 := by rw [inner_sub_right, ← hu]; linarith
        rw [tw_inner aw, det_zero_of_along hn hw h s1 s2 s3 s4, mul_zero]
      inj := fun p hp q hq e => by
        by_contra hne
        refine gen _ (M1 p hp q hq) (sub_ne_zero.2 (Ne.symm hne)) ?_
        rw [inner_sub_left, real_inner_comm, real_inner_comm w' p, e, sub_self] }
  have side : ∀ {p q}, RimEdge V ((1 : ℝ) • w') p q → Side V (fun v => ⟪a, v⟫) (fun v => ⟪Minimality.cross w' a, v⟫) p q := by
    intro p q hpq
    rw [one_smul] at hpq
    exact ⟨hpq.1, hpq.2.1, hpq.2.2.1, fun v hv v1 v2 => by
      rw [tw_inner aw]; exact mul_pos aa (hpq.2.2.2 v hv v1 v2)⟩
  -- the outline of the second view
  obtain ⟨p₁, hp₁, h01, -⟩ := third p₀ p₀
  obtain ⟨p₂, hp₂, h02, h12⟩ := third p₀ p₁
  obtain ⟨x₀, y₀, he⟩ := TwoSides.exists_rimEdge hgen hp₀ hp₁ hp₂ h01.symm h02.symm h12.symm
  obtain ⟨r, hr, hr1, hr2⟩ := third x₀ y₀
  have hw' : w' ≠ 0 := by
    rintro rfl
    have := he.2.2.2 r hr hr1 hr2
    rw [show Minimality.det3 (y₀ - x₀) (r - x₀) 0 = 0 from inner_zero_right _] at this
    exact lt_irrefl _ this
  have he' : RimEdge V ((1 : ℝ) • w') x₀ y₀ := by rwa [one_smul]
  have cm : ∀ z, ⟪z, w'⟫ = ⟪w', z⟫ := fun z => real_inner_comm _ _
  by_cases pk : ∃ x y z, RimEdge V ((1 : ℝ) • w') x y ∧ RimEdge V ((1 : ℝ) • w') y z ∧ ⟪w', x⟫ ≤ ⟪w', y⟫ ∧ ⟪w', z⟫ ≤ ⟪w', y⟫
  · obtain ⟨s, t, r', e1, e2, d1, d2⟩ := pk
    refine hasInwardMotion_of_localPeaks (top := t) (Or.inl rfl) hw' hgen he' hr hr1 hr2 fun x y z e3 e4 hy => ?_
    by_contra hcon
    push Not at hcon
    rw [cm, cm, cm] at hcon
    exact hy (scene.no_two (side e3) (side e4) (side e1) (side e2) hcon.1 hcon.2 d1 d2)
  · refine hasInwardMotion_of_localPeaks (top := 0) (Or.inl rfl) hw' hgen he' hr hr1 hr2 fun x y z e3 e4 hy => ?_
    by_contra hcon
    push Not at hcon
    rw [cm, cm, cm] at hcon
    exact pk ⟨x, y, z, e3, e4, hcon.1, hcon.2⟩

/-- The vertices of the convex hull. -/
theorem exists_vertices (V : Finset ℝ³) : ∃ W ⊆ V, ConvexIndependent ℝ ((↑) : W → ℝ³) ∧
    convexHull ℝ (W : Set ℝ³) = convexHull ℝ (V : Set ℝ³) := by
  classical
  have hsub : (convexHull ℝ (V : Set ℝ³)).extremePoints ℝ ⊆ V := extremePoints_convexHull_subset
  have fin := V.finite_toSet.subset hsub
  have VS : (fin.toFinset : Set ℝ³) = (convexHull ℝ (V : Set ℝ³)).extremePoints ℝ := fin.coe_toFinset
  refine ⟨fin.toFinset, fun v hv => hsub (fin.mem_toFinset.1 hv), ?_, ?_⟩
  · have := (convex_convexHull ℝ (V : Set ℝ³)).convexIndependent_extremePoints
    rw [← VS] at this
    exact this
  · have := closure_convexHull_extremePoints (V.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull ℝ _)
    rwa [← VS, (fin.toFinset.finite_toSet.isClosed_convexHull ℝ).closure_eq] at this

/-- **The depth increases on one side of the outline and decreases on the other one.** No symmetry is needed. -/
theorem isLocallyRupert_of_climbs (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hn : n ≠ 0) (hw : w ≠ 0)
    (h : ⟪n, w⟫ = 0) (h1 : Climbs V o n w 1) (h2 : Climbs V o n w (-1)) : IsLocallyRupert V := by
  obtain ⟨W, hW, ci, hull⟩ := exists_vertices V
  have max : ∀ (f x : ℝ³), (∀ v ∈ W, ⟪f, v⟫ ≤ ⟪f, x⟫) → ∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, x⟫ := by
    intro f x hf v hv
    have : v ∈ convexHull ℝ (W : Set ℝ³) := hull ▸ subset_convexHull ℝ _ hv
    exact convexHull_min (t := {v | ⟪f, v⟫ ≤ ⟪f, x⟫}) (fun v hv => hf v hv) (convex_halfSpace_le (innerₛₗ ℝ f).isLinear _) this
  have res : ∀ s, Climbs V o n w s → Climbs W o n w s := fun s hs f f0 fw p hp q hq hpq hf =>
    hs f f0 fw p (hW hp) q (hW hq) hpq fun v hv =>
      ⟨max f p (fun v hv => (hf v hv).1) v hv, max f q (fun v hv => (hf v hv).2) v hv⟩
  exact (hasInwardMotion_of_convexHull_eq hull
    (hasInwardMotion_of_climbs ci (hull ▸ hi) hn hw h (res 1 h1) (res (-1) h2))).isLocallyRupert

/-! ## A mirror -/

theorem det3_mir {a b : ℝ³} (hn : ‖n‖ = 1) (h : ⟪n, w⟫ = 0) :
    Minimality.det3 (a - (2 * ⟪a, n⟫) • n) (b - (2 * ⟪b, n⟫) • n) w = -Minimality.det3 a b w := by
  have nn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have e : Minimality.det3 (a - (2 * ⟪a, n⟫) • n) (b - (2 * ⟪b, n⟫) • n) w =
      Minimality.det3 a b w - 2 * (⟪n, n⟫ * Minimality.det3 a b w - ⟪n, w⟫ * Minimality.det3 a b n) := by
    vec; ring
  rw [e, nn, h]; ring

/-- A side of the outline and two of its points, seen in the mirror. -/
theorem exists_mir (hn : ‖n‖ = 1) (h : ⟪n, w⟫ = 0) (hm : ∀ p ∈ V, p - (2 * ⟪p - o, n⟫) • n ∈ V) {f p q : ℝ³} (f0 : f ≠ 0)
    (fw : ⟪f, w⟫ = 0) (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q) (hf : ∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, p⟫ ∧ ⟪f, v⟫ ≤ ⟪f, q⟫) :
    ∃ f' : ℝ³, f' ≠ 0 ∧ ⟪f', w⟫ = 0 ∧ ⟪f', n⟫ = -⟪f, n⟫ ∧ ∃ p' ∈ V, ∃ q' ∈ V, p' ≠ q' ∧
      (∀ v ∈ V, ⟪f', v⟫ ≤ ⟪f', p'⟫ ∧ ⟪f', v⟫ ≤ ⟪f', q'⟫) ∧ ⟪n, p' - o⟫ = -⟪n, p - o⟫ ∧ ⟪n, q' - o⟫ = -⟪n, q - o⟫ ∧
      (∀ x, ⟪x, n⟫ = 0 → ⟪x, p'⟫ = ⟪x, p⟫ ∧ ⟪x, q'⟫ = ⟪x, q⟫) ∧
      Minimality.det3 f' (q' - p') w = -Minimality.det3 f (q - p) w := by
  have nn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have ht : ∀ x : ℝ³, ⟪n, x - (2 * ⟪x - o, n⟫) • n - o⟫ = -⟪n, x - o⟫ := fun x => by
    rw [sub_right_comm, inner_sub_right, real_inner_smul_right, nn, real_inner_comm]; ring
  have val : ∀ x : ℝ³, ⟪f - (2 * ⟪f, n⟫) • n, x⟫ = ⟪f, x - (2 * ⟪x - o, n⟫) • n⟫ - 2 * ⟪f, n⟫ * ⟪o, n⟫ := fun x => by
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      real_inner_comm n x]; ring
  have invol : ∀ x : ℝ³, x - (2 * ⟪x - o, n⟫) • n - (2 * ⟪x - (2 * ⟪x - o, n⟫) • n - o, n⟫) • n = x := fun x => by
    rw [real_inner_comm n (x - (2 * ⟪x - o, n⟫) • n - o), ht, real_inner_comm]; module
  refine ⟨f - (2 * ⟪f, n⟫) • n, ?_, ?_, ?_, p - (2 * ⟪p - o, n⟫) • n, hm p hp, q - (2 * ⟪q - o, n⟫) • n, hm q hq, ?_, ?_,
    ht p, ht q, ?_, ?_⟩
  · intro e
    apply f0
    have : ⟪f - (2 * ⟪f, n⟫) • n, n⟫ = 0 := by rw [e, inner_zero_left]
    rw [inner_sub_left, real_inner_smul_left, nn] at this
    have : ⟪f, n⟫ = 0 := by linarith
    rwa [this, mul_zero, zero_smul, sub_zero] at e
  · rw [inner_sub_left, real_inner_smul_left, fw, h]; ring
  · rw [inner_sub_left, real_inner_smul_left, nn]; ring
  · intro e
    apply hpq
    rw [← invol p, ← invol q, e]
  · intro v hv
    have := hf _ (hm v hv)
    rw [val, val, val, invol, invol]
    constructor <;> linarith [this.1, this.2]
  · intro x hx
    simp only [inner_sub_right, real_inner_smul_right, hx, mul_zero, sub_zero, and_self]
  · have e : q - (2 * ⟪q - o, n⟫) • n - (p - (2 * ⟪p - o, n⟫) • n) = (q - p) - (2 * ⟪q - p, n⟫) • n := by
      rw [show q - p = (q - o) - (p - o) by abel, inner_sub_left (q - o)]; module
    rw [e, det3_mir hn h]

/-- With a mirror it is enough to look at one half of the outline. -/
theorem climbs_of_mirror (hn : ‖n‖ = 1) (h : ⟪n, w⟫ = 0) (hm : ∀ p ∈ V, p - (2 * ⟪p - o, n⟫) • n ∈ V)
    (H : ∀ f : ℝ³, f ≠ 0 → ⟪f, w⟫ = 0 → 0 ≤ ⟪f, n⟫ → ∀ p ∈ V, ∀ q ∈ V, p ≠ q →
      0 ≤ ⟪n, p - o⟫ → 0 ≤ ⟪n, q - o⟫ → (∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, p⟫ ∧ ⟪f, v⟫ ≤ ⟪f, q⟫) →
      0 ≤ Minimality.det3 f (q - p) w → ⟪w, p⟫ < ⟪w, q⟫) :
    Climbs V o n w 1 ∧ Climbs V o n w (-1) := by
  have one : Climbs V o n w 1 := by
    intro f f0 fw p hp q hq hpq hf hd hs
    rw [one_mul] at hs ⊢
    rw [one_mul]
    have pos : 0 < ⟪f, n⟫ → ∀ x ∈ V, (∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, x⟫) → 0 ≤ ⟪n, x - o⟫ := by
      intro k x hx hxf
      have := hxf _ (hm x hx)
      rw [inner_sub_right, real_inner_smul_right] at this
      by_contra hcon
      push Not at hcon
      rw [real_inner_comm] at hcon
      linarith only [this, mul_neg_of_neg_of_pos hcon k]
    rcases hs with k | ⟨k, k1, k2⟩
    · exact H f f0 fw k.le p hp q hq hpq (pos k p hp fun v hv => (hf v hv).1)
        (pos k q hq fun v hv => (hf v hv).2) hf hd
    · exact H f f0 fw k.ge p hp q hq hpq (by linarith) (by linarith) hf hd
  refine ⟨one, ?_⟩
  intro f f0 fw p hp q hq hpq hf hd hs
  obtain ⟨f', f0', fw', fn', p', hp', q', hq', hpq', hf', sp, sq, dep, det⟩ := exists_mir hn h hm f0 fw hp hq hpq hf
  obtain ⟨d1, d2⟩ := dep w (by rw [real_inner_comm]; exact h)
  have key := one f' f0' fw' q' hq' p' hp' hpq'.symm (fun v hv => (hf' v hv).symm) ?_ ?_
  · rw [d1, d2] at key; linarith
  · have : Minimality.det3 f' (p' - q') w = -Minimality.det3 f' (q' - p') w := by vec; ring
    rw [this, det, neg_neg]; exact hd
  · rw [fn', sp, sq]
    rcases hs with k | ⟨k, k1, k2⟩
    · left; linarith
    · right; exact ⟨by rw [k]; ring, by linarith, by linarith⟩

end

/-! ## The condition with heights -/

/-- A farthest point in a direction perpendicular to `w` is on the outline. -/
theorem outline_of_max {V : Finset ℝ³} {f w p : ℝ³} (f0 : f ≠ 0) (fw : ⟪f, w⟫ = 0) (h : ∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, p⟫) (t : ℝ) :
    p + t • w ∉ interior (convexHull ℝ (V : Set ℝ³)) := by
  intro hx
  have hull : ∀ y ∈ convexHull ℝ (V : Set ℝ³), ⟪f, y⟫ ≤ ⟪f, p⟫ := fun y hy =>
    convexHull_min (t := {v | ⟪f, v⟫ ≤ ⟪f, p⟫}) (fun v hv => h v hv) (convex_halfSpace_le (innerₛₗ ℝ f).isLinear _) hy
  have : ∀ᶠ s in nhds (0 : ℝ), p + t • w + s • f ∈ convexHull ℝ (V : Set ℝ³) := by
    have : Filter.Tendsto (fun s : ℝ => p + t • w + s • f) (nhds 0) (nhds (p + t • w + (0 : ℝ) • f)) :=
      (by fun_prop : Continuous fun s : ℝ => p + t • w + s • f).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 this
  have a := hull _ (H (show dist (ε / 2) 0 < ε by simp [abs_of_pos hε]; linarith))
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, fw] at a
  linarith only [a, mul_pos (half_pos hε) (real_inner_self_pos.2 f0)]

/-- On the side of `n`, going counterclockwise means going up. -/
theorem up_of_ccw {n w f d : ℝ³} (hn : n ≠ 0) (hw : w ≠ 0) (h : ⟪n, w⟫ = 0) (f0 : f ≠ 0) (fw : ⟪f, w⟫ = 0)
    (fn : 0 ≤ ⟪f, n⟫) (fd : ⟪f, d⟫ = 0) (hd : 0 ≤ Minimality.det3 f d w) : 0 ≤ ⟪Minimality.cross w n, d⟫ := by
  have nn := real_inner_self_pos.2 hn
  have ww := real_inner_self_pos.2 hw
  have e1 : ⟪n, n⟫ * Minimality.det3 f d w = ⟪f, n⟫ * ⟪Minimality.cross w n, d⟫ - ⟪Minimality.cross w n, f⟫ * ⟪n, d⟫ +
      ⟪n, w⟫ * Minimality.det3 f d n := by vec; ring
  have e2 : ⟪w, w⟫ * ⟪n, n⟫ * ⟪f, d⟫ = ⟪w, w⟫ * ⟪f, n⟫ * ⟪n, d⟫ + ⟪Minimality.cross w n, f⟫ * ⟪Minimality.cross w n, d⟫ +
      ⟪n, n⟫ * ⟪f, w⟫ * ⟪w, d⟫ + ⟪n, w⟫ * (⟪f, d⟫ * ⟪n, w⟫ - ⟪f, w⟫ * ⟪n, d⟫ - ⟪w, d⟫ * ⟪f, n⟫) := by vec; ring
  rw [h] at e1 e2
  rw [fw, fd] at e2
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy⟩ : ∃ y, y = ⟪Minimality.cross w n, d⟫ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ⟪Minimality.cross w n, f⟫ := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = ⟪n, d⟫ := ⟨_, rfl⟩
  rw [← hy] at hcon e1 e2
  rw [← hb, ← hx] at e1 e2
  have k0 := mul_nonneg nn.le hd
  have k1 : (⟪f, n⟫ * y - b * x) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hcon.le
  have e3 : ⟪w, w⟫ * ⟪f, n⟫ * x + b * y = 0 := by linarith
  have k2 : ⟪f, n⟫ * (y ^ 2 + ⟪w, w⟫ * x ^ 2) ≤ 0 := le_of_eq_of_le (by linear_combination x * e3) k1
  have k3 : 0 < y ^ 2 + ⟪w, w⟫ * x ^ 2 := add_pos_of_pos_of_nonneg (by nlinarith only [hcon]) (mul_nonneg ww.le (sq_nonneg x))
  have k4 : ⟪f, n⟫ = 0 := le_antisymm (not_lt.1 fun g => absurd (mul_pos g k3) (not_lt.2 k2)) fn
  have k5 : b = 0 := by
    rw [k4] at e2
    exact (mul_eq_zero.1 (show b * y = 0 by linarith)).resolve_right hcon.ne
  exact f0 (eq_zero_of_perp hn hw h (by rw [real_inner_comm]; exact k4) (hb ▸ k5) (by rw [real_inner_comm]; exact fw))

theorem _root_.MinimalityExtra.viewInAMirrorPlaneIsLocallyRupert : ViewInAMirrorPlaneIsLocallyRupert := by
  intro V o n e w hi hn he hw hne h hew hm H
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have nn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have ww := real_inner_self_pos.2 hw
  have wn : ⟪w, n⟫ = 0 := by rw [real_inner_comm]; exact h
  -- `e` is a multiple of `w × n`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ⟪w, w⟫ • e = c • Minimality.cross w n := by
    refine ⟨⟪Minimality.cross w n, e⟫, sub_eq_zero.1 (eq_zero_of_perp n0 hw h ?_ ?_ ?_)⟩
    · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hne]
      have : ⟪n, Minimality.cross w n⟫ = 0 := by vec; ring
      rw [this]; ring
    · have : ⟪Minimality.cross w n, Minimality.cross w n⟫ = ⟪w, w⟫ * ⟪n, n⟫ - ⟪n, w⟫ * ⟪n, w⟫ := by vec; ring
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, this, nn, h]; ring
    · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm e w, hew]
      have : ⟪w, Minimality.cross w n⟫ = 0 := by vec; ring
      rw [this]; ring
  have hc' : ∀ x, ⟪w, w⟫ * ⟪e, x⟫ = c * ⟪Minimality.cross w n, x⟫ := fun x => by
    rw [← real_inner_smul_left, hc, real_inner_smul_left]
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact he ((smul_eq_zero.1 hc).resolve_left ww.ne')
  -- it is enough that `q` is not below `p`
  have fin : ∀ f : ℝ³, f ≠ 0 → ⟪f, w⟫ = 0 → ∀ p ∈ V, ∀ q ∈ V, p ≠ q → 0 ≤ ⟪n, p - o⟫ → 0 ≤ ⟪n, q - o⟫ →
      (∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, p⟫ ∧ ⟪f, v⟫ ≤ ⟪f, q⟫) → 0 ≤ c * ⟪Minimality.cross w n, q - p⟫ → ⟪w, p⟫ < ⟪w, q⟫ := by
    intro f f0 fw p hp q hq hpq sp sq hf hd
    refine H p hp q hq hpq sp sq (outline_of_max f0 fw fun v hv => (hf v hv).1) (outline_of_max f0 fw fun v hv => (hf v hv).2) ?_
    rw [← hc'] at hd
    have := nonneg_of_mul_nonneg_right hd ww
    rw [inner_sub_right] at this
    exact sub_nonneg.1 this
  have eq : ∀ {f p q : ℝ³}, p ∈ V → q ∈ V → (∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, p⟫ ∧ ⟪f, v⟫ ≤ ⟪f, q⟫) → ⟪f, q - p⟫ = 0 := by
    intro f p q hp hq hf
    rw [inner_sub_right]; linarith [(hf p hp).2, (hf q hq).1]
  rcases lt_or_gt_of_ne c0 with g | g
  · -- use the other half of the outline
    have n0' : -n ≠ 0 := neg_ne_zero.2 n0
    have h' : ⟪-n, w⟫ = 0 := by rw [inner_neg_left, h, neg_zero]
    have hm' : ∀ p ∈ V, p - (2 * ⟪p - o, -n⟫) • -n ∈ V := fun p hp => by
      have : p - (2 * ⟪p - o, -n⟫) • -n = p - (2 * ⟪p - o, n⟫) • n := by rw [inner_neg_right]; module
      rw [this]; exact hm p hp
    obtain ⟨h1, h2⟩ := climbs_of_mirror (by rwa [norm_neg]) h' hm' fun f f0 fw fn p hp q hq hpq sp sq hf hd => by
      have a := up_of_ccw n0' hw h' f0 fw fn (eq hp hq hf) hd
      have b : ∀ x, ⟪Minimality.cross w (-n), x⟫ = -⟪Minimality.cross w n, x⟫ := fun x => by
        simp only [in3, cross_apply_zero, cross_apply_one, cross_apply_two, PiLp.neg_apply]; ring
      rw [b] at a
      rw [inner_neg_left] at sp sq
      obtain ⟨f', f0', fw', -, p', hp', q', hq', hpq', hf', sp', sq', dep, -⟩ := exists_mir hn h hm f0 fw hp hq hpq hf
      have key := fin f' f0' fw' p' hp' q' hq' hpq' (by linarith) (by linarith) hf' ?_
      · rwa [(dep w wn).1, (dep w wn).2] at key
      · have un := dep (Minimality.cross w n) (by vec; ring)
        rw [inner_sub_right, un.1, un.2, ← inner_sub_right]
        exact mul_nonneg_of_nonpos_of_nonpos g.le (by linarith)
    exact isLocallyRupert_of_climbs hi n0' hw h' h1 h2
  · obtain ⟨h1, h2⟩ := climbs_of_mirror hn h hm fun f f0 fw fn p hp q hq hpq sp sq hf hd =>
      fin f f0 fw p hp q hq hpq sp sq hf (mul_nonneg g.le (up_of_ccw n0 hw h f0 fw fn (eq hp hq hf) hd))
    exact isLocallyRupert_of_climbs hi n0 hw h h1 h2

/-- The conditions can be satisfied: a tetrahedron with two vertices in the mirror `x = 0`. -/
example : ∀ p ∈ ({!₂[0, 0, 0], !₂[1, 1, 1], !₂[-1, 1, 1], !₂[0, 2, 3]} : Set ℝ³),
    ∀ q ∈ ({!₂[0, 0, 0], !₂[1, 1, 1], !₂[-1, 1, 1], !₂[0, 2, 3]} : Set ℝ³), p ≠ q → 0 ≤ p 0 → 0 ≤ q 0 → p 1 ≤ q 1 → p 2 < q 2 := by
  intro p hp q hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;> norm_num

end MinimalityExtra.MirrorPlaneView
