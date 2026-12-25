module

public import MinimalityExtra.EdgeViewFan
public import MinimalityExtra.ChordWalls

/-!
# A view next to a given one, in coordinates

`exists_tilted_outline`: next to a view there is one in general position, tilted in a given direction. If the solid does not open there, then the heights alternate around every corner of the
outline. No two vertices have to be on a line of sight. `chain`: the case that only four other vertices can be on the outline.
-/

@[expose] public section

namespace MinimalityExtra.TiltedOutline

open scoped RealInnerProductSpace
open Minimality hiding pt
open Minimality.EdgeShadow Minimality.EdgeViewFan
open MinimalityExtra.SliceMirror (pt det2 orient)
open MinimalityExtra.ChordWalls (dot)

/-! ## The outline of points of the plane -/

section
variable {n : ℕ} (Y : Fin n → ℝ × ℝ)

/-- All other points are strictly to the left of the line from `i` to `j`. -/
def Side (i j : Fin n) : Prop := i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → 0 < orient (Y i) (Y j) (Y k)

/-- The point `i` is a corner of the outline. -/
def Rim (i : Fin n) : Prop := ∃ j, Side Y i j

variable {Y}

/-- A point inside a triangle is not a corner. -/
theorem not_rim {x a b e : Fin n} (h1 : 0 < orient (Y a) (Y b) (Y x)) (h2 : 0 < orient (Y b) (Y e) (Y x)) (h3 : 0 < orient (Y e) (Y a) (Y x)) : ¬ Rim Y x := by
  rintro ⟨j, hj, hl⟩
  have z : ∀ k, 0 ≤ orient (Y x) (Y j) (Y k) := fun k => by
    by_cases e1 : k = x
    · rw [e1]; simp [orient, det2]
    · by_cases e2 : k = j
      · rw [e2]; simp only [orient, det2]; apply le_of_eq; ring
      · exact (hl k e1 e2).le
  have k : orient (Y b) (Y e) (Y x) * orient (Y x) (Y j) (Y a) + orient (Y e) (Y a) (Y x) * orient (Y x) (Y j) (Y b) +
      orient (Y a) (Y b) (Y x) * orient (Y x) (Y j) (Y e) = 0 := by
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have k1 := mul_nonneg h2.le (z a)
  have k2 := mul_nonneg h3.le (z b)
  have k3 := mul_nonneg h1.le (z e)
  have za : orient (Y x) (Y j) (Y a) = 0 := (mul_eq_zero.1 (by linarith : orient (Y b) (Y e) (Y x) * orient (Y x) (Y j) (Y a) = 0)).resolve_left h2.ne'
  have zb : orient (Y x) (Y j) (Y b) = 0 := (mul_eq_zero.1 (by linarith : orient (Y e) (Y a) (Y x) * orient (Y x) (Y j) (Y b) = 0)).resolve_left h3.ne'
  have ax : a ≠ x := by rintro rfl; simp [orient, det2] at h1
  have bx : b ≠ x := by rintro rfl; simp [orient, det2] at h2
  have aj : a = j := by by_contra hc; exact (hl a ax hc).ne' za
  have bj : b = j := by by_contra hc; exact (hl b bx hc).ne' zb
  rw [aj, bj] at h1; simp [orient, det2] at h1

/-- The heights of `x`, `y`, `z` around the corner `t` alternate. -/
def Alt (D : Fin n → ℝ) (t x y z : Fin n) : Prop :=
  (D x < D y ∧ D x < D t ∧ D z < D y ∧ D z < D t) ∨ (D y < D x ∧ D t < D x ∧ D y < D z ∧ D t < D z)

/-- If only `a`, `b`, `c`, `d` can be corners besides `t`, in this order, then the heights of three of them alternate with that of `t`. -/
theorem chain {D : Fin n → ℝ} {t : Fin n} (a b c d : Fin n) (vis : ∀ i, i ≠ t → Rim Y i → i = a ∨ i = b ∨ i = c ∨ i = d)
    (ab : Rim Y a → Rim Y b → 0 < orient (Y t) (Y a) (Y b)) (ac : 0 < orient (Y t) (Y a) (Y c)) (ad : 0 < orient (Y t) (Y a) (Y d))
    (bc : Rim Y b → Rim Y c → 0 < orient (Y t) (Y b) (Y c)) (bd : 0 < orient (Y t) (Y b) (Y d)) (cd : 0 < orient (Y t) (Y c) (Y d))
    (h : ∃ x y z, Rim Y x ∧ Rim Y y ∧ Rim Y z ∧ x ≠ t ∧ y ≠ t ∧ z ≠ t ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      0 < orient (Y t) (Y x) (Y y) ∧ 0 < orient (Y t) (Y y) (Y z) ∧ 0 < orient (Y t) (Y x) (Y z) ∧ Alt D t x y z) :
    Alt D t a b c ∨ Alt D t a b d ∨ Alt D t a c d ∨ Alt D t b c d := by
  have fl : ∀ p q r, orient p r q = -orient p q r := fun p q r => by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  obtain ⟨x, y, z, sx, sy, sz, x1, y1, z1, xy, yz, xz, o1, o2, o3, hq⟩ := h
  have no : ∀ {i j}, 0 < orient (Y t) (Y i) (Y j) → 0 < orient (Y t) (Y j) (Y i) → False := fun {i j} h1 h2 => by
    rw [fl] at h2; linarith
  rcases vis x x1 sx with rfl | rfl | rfl | rfl <;> rcases vis y y1 sy with rfl | rfl | rfl | rfl <;>
    rcases vis z z1 sz with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl xy
    | exact absurd rfl yz
    | exact absurd rfl xz
    | exact Or.inl hq
    | exact Or.inr (Or.inl hq)
    | exact Or.inr (Or.inr (Or.inl hq))
    | exact Or.inr (Or.inr (Or.inr hq))
    | exact (no ac o1).elim
    | exact (no ac o2).elim
    | exact (no ac o3).elim
    | exact (no ad o1).elim
    | exact (no ad o2).elim
    | exact (no ad o3).elim
    | exact (no bd o1).elim
    | exact (no bd o2).elim
    | exact (no bd o3).elim
    | exact (no cd o2).elim
    | exact (no (ab sy sx) o1).elim
    | exact (no (bc sy sx) o1).elim
    | exact (no (bc sz sy) o2).elim

end

/-! ## The tilt -/

/-- **A view in general position next to a given one.** The view `(1, g)` is tilted a little toward `(0, w)`. The point `i` is seen at `Y i`, and at `Y' i` after the tilt. If the solid does not
open there, then the heights alternate around every corner `t` of the outline. -/
theorem exists_tilted_outline {n : ℕ} {h : Fin n → ℝ} {P Y : Fin n → ℝ × ℝ} {g : ℝ × ℝ} {D : Fin n → ℝ} (w : ℝ × ℝ)
    (hY : ∀ i, Y i = P i - h i • g) (hD : ∀ i, D i = h i + dot g (P i))
    (hcol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Minimality.cross (pt (h j) (P j) - pt (h i) (P i)) (pt (h k) (P k) - pt (h i) (P i)) ≠ 0)
    (hinj : Function.Injective fun i => pt (h i) (P i)) (hN : ¬ HasInwardMotion (Finset.univ.image fun i => pt (h i) (P i))) :
    ∃ (Y' : Fin n → ℝ × ℝ) (D' : Fin n → ℝ),
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient (Y' i) (Y' j) (Y' k) ≠ 0) ∧
      (∀ i j k, (0 < orient (Y i) (Y j) (Y k) ∨ orient (Y i) (Y j) (Y k) = 0 ∧
        0 < (h j - h i) * det2 (P k - P i) w - (h k - h i) * det2 (P j - P i) w) → 0 < orient (Y' i) (Y' j) (Y' k)) ∧
      (∀ i j, Side Y' i j → Rim Y' j) ∧
      (∀ i j, (D i < D j ∨ D i = D j ∧ dot w (P i) < dot w (P j)) → D' i < D' j) ∧
      ∀ t r, Rim Y' t → ¬ Rim Y' r → ∃ x y z, Rim Y' x ∧ Rim Y' y ∧ Rim Y' z ∧ x ≠ t ∧ y ≠ t ∧ z ≠ t ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        0 < orient (Y' t) (Y' x) (Y' y) ∧ 0 < orient (Y' t) (Y' y) (Y' z) ∧ 0 < orient (Y' t) (Y' x) (Y' z) ∧ Alt D' t x y z := by
  classical
  set q : Fin n → ℝ³ := fun i => pt (h i) (P i) with hq
  set V := Finset.univ.image q with hV
  have mem : ∀ i, q i ∈ V := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have ip : ∀ i s w, ⟪q i, pt s w⟫ = h i * s + (P i).1 * w.1 + (P i).2 * w.2 := fun i s w => by
    simp only [hq, pt, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  let M : Finset ℝ³ := ((Finset.univ : Finset (Fin n × Fin n × Fin n)).image fun r => Minimality.cross (q r.2.1 - q r.1) (q r.2.2 - q r.1)) ∪
    ((Finset.univ : Finset (Fin n × Fin n)).image fun r => q r.2 - q r.1) ∪ {pt 1 0}
  obtain ⟨W, hw, hw0⟩ := exists_generic_view M (pt 1 g) (pt 0 w)
  have M1 : ∀ i j k, Minimality.cross (q j - q i) (q k - q i) ∈ M := fun i j k =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(i, j, k), Finset.mem_univ _, rfl⟩))
  have M2 : ∀ i j, q j - q i ∈ M := fun i j => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩))
  have M3 : pt 1 0 ∈ M := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have W0 : 0 < W 0 := by
    have := hw _ M3 (Or.inl (by simp [pt, PiLp.inner_apply, Fin.sum_univ_three]))
    simpa [pt, PiLp.inner_apply, Fin.sum_univ_three] using this
  obtain ⟨g', hg'⟩ : ∃ g' : ℝ × ℝ, g' = (W 1 / W 0, W 2 / W 0) := ⟨_, rfl⟩
  have eW : W = pt (W 0) (W 0 * g'.1, W 0 * g'.2) := by
    ext l; fin_cases l <;> simp [pt, hg'] <;> field_simp
  have tr0 : ∀ i j k, Minimality.det3 (q j - q i) (q k - q i) (pt 1 g) = orient (Y i) (Y j) (Y k) := fun i j k => by
    rw [hq, MinimalityExtra.SliceMirror.det3_pt, hY, hY, hY]
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have tr1 : ∀ i j k, Minimality.det3 (q j - q i) (q k - q i) (pt 0 w) = (h j - h i) * det2 (P k - P i) w - (h k - h i) * det2 (P j - P i) w := fun i j k => by
    rw [hq, MinimalityExtra.SliceMirror.det3_pt]; ring
  have tr : ∀ i j k, Minimality.det3 (q j - q i) (q k - q i) W = W 0 * orient (P i - h i • g') (P j - h j • g') (P k - h k • g') := fun i j k => by
    conv_lhs => rw [eW]
    rw [hq, MinimalityExtra.SliceMirror.det3_pt]
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have dp : ∀ i, ⟪q i, W⟫ = W 0 * (h i + dot g' (P i)) := fun i => by
    conv_lhs => rw [eW]
    rw [ip]; simp only [dot]; ring
  have dlt : ∀ i j, ⟪q i, W⟫ < ⟪q j, W⟫ ↔ h i + dot g' (P i) < h j + dot g' (P j) := fun i j => by
    rw [dp, dp]; exact mul_lt_mul_iff_right₀ W0
  have hgen : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → Minimality.det3 (y - x) (z - x) W ≠ 0 := by
    intro x hx y hy z hz h1 h2 h3
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    exact hw0 _ (M1 i j k) (hcol i j k (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e])) (fun e => h3 (by rw [e])))
  have hdep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ⟪x, W⟫ ≠ ⟪y, W⟫ := by
    intro x hx y hy h1 h2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact hw0 _ (M2 j i) (sub_ne_zero.2 h1) (by rw [inner_sub_left, h2, sub_self])
  have side : ∀ i j, Side (fun i => P i - h i • g') i j ↔ RimEdge V W (q i) (q j) := by
    intro i j
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨mem i, mem j, fun e => h1 (hinj e), fun z hz e1 e2 => ?_⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      rw [tr]; exact mul_pos W0 (h2 k (fun e => e1 (by rw [e])) (fun e => e2 (by rw [e])))
    · rintro ⟨-, -, h1, h2⟩
      refine ⟨fun e => h1 (by rw [e]), fun k e1 e2 => ?_⟩
      have := h2 (q k) (mem k) (fun e => e1 (hinj e)) (fun e => e2 (hinj e))
      rw [tr] at this; exact pos_of_mul_pos_right this W0.le
  have rim : ∀ i, Rim (fun i => P i - h i • g') i ↔ OnRim V W (q i) := by
    intro i
    constructor
    · rintro ⟨j, hj⟩; exact ⟨q j, (side i j).1 hj⟩
    · rintro ⟨y, hy⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy.2.1
      exact ⟨j, (side i j).2 hy⟩
  refine ⟨fun i => P i - h i • g', fun i => h i + dot g' (P i), fun i j k h1 h2 h3 => ?_, fun i j k hp => ?_, fun i j hs => ?_, fun i j hd => ?_, fun t r ht hr => ?_⟩
  · have := hw0 _ (M1 i j k) (hcol i j k h1 h2 h3)
    rw [← det3_eq, tr] at this
    exact right_ne_zero_of_mul this
  · have := hw _ (M1 i j k) (by rwa [← det3_eq, ← det3_eq, tr0, tr1])
    rw [← det3_eq, tr] at this
    exact pos_of_mul_pos_right this W0.le
  · rw [rim]; exact ((side i j).1 hs).exists_next hgen
  · rw [← dlt]
    have := hw _ (M2 i j) (by
      simp only [inner_sub_left, ip]
      rw [hD, hD] at hd
      simp only [dot] at hd
      rcases hd with hd | ⟨h1, h2⟩
      · left; linarith
      · right; exact ⟨by linarith, by linarith⟩)
    rw [inner_sub_left] at this; linarith
  · have W1 : W ≠ 0 := fun e => by rw [e] at W0; simp at W0
    obtain ⟨x, y, z, Rx, Ry, Rz, a1, a2, a3, a4, a5, a6, o1, o2, o3, -, hh⟩ := fan_of_generic W1 hgen hdep ((rim t).1 ht)
      ⟨q r, mem r, fun e => hr (by rw [hinj e]; exact ht), fun y hy e => hr ((rim r).2 (e ▸ hy.exists_next hgen))⟩ hN
    have mv : ∀ {x}, OnRim V W x → x ∈ V := fun ⟨_, h⟩ => h.1
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (mv Rx)
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mv Ry)
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (mv Rz)
    rw [tr] at o1 o2 o3
    simp only [dlt] at hh
    exact ⟨x, y, z, (rim x).2 Rx, (rim y).2 Ry, (rim z).2 Rz, fun e => a1 (by rw [e]), fun e => a2 (by rw [e]), fun e => a3 (by rw [e]),
      fun e => a4 (by rw [e]), fun e => a5 (by rw [e]), fun e => a6 (by rw [e]), pos_of_mul_pos_right o1 W0.le, pos_of_mul_pos_right o2 W0.le,
      pos_of_mul_pos_right o3 W0.le, hh⟩

end MinimalityExtra.TiltedOutline
