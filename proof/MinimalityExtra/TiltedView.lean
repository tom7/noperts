module

public import MinimalityExtra.TiltedFan
public import MinimalityExtra.EdgeViewPlane
public import MinimalityExtra.ChordWalls

/-!
# A view along an edge, tilted toward the tip

`fan_tip` is `EdgeViewPlane.fan_plane` for a solid with a vertex `pt 0 0` (the tip) that is not at an end of the edge. The view is tilted so that one end of the edge moves toward the tip. If two
vertices have the same height in the view along the edge, then the tilt decides which one is higher; so the theorem also applies if there are ties.

`chain3`, `chain4`: the case that only three or four other vertices can be on the outline.
-/

@[expose] public section

namespace MinimalityExtra.TiltedView

open scoped RealInnerProductSpace
open Minimality hiding pt
open Minimality.EdgeViewFan
open MinimalityExtra.SliceMirror (pt det2 orient)
open MinimalityExtra.ChordWalls (dot)

/-! ## Points that are not on the boundary -/

theorem eq_of_vanish {x y z p q : ℝ × ℝ} (h : 0 < orient x y z) (hx : orient p q x = 0) (hy : orient p q y = 0) (hz : orient p q z = 0) : p = q := by
  simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at h hx hy hz
  have e1 : ((y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)) * (q.1 - p.1) = 0 := by
    linear_combination (y.1 - x.1) * (hz - hx) - (z.1 - x.1) * (hy - hx)
  have e2 : ((y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)) * (q.2 - p.2) = 0 := by
    linear_combination (y.2 - x.2) * (hz - hx) - (z.2 - x.2) * (hy - hx)
  have g1 := (mul_eq_zero.1 e1).resolve_left h.ne'
  have g2 := (mul_eq_zero.1 e2).resolve_left h.ne'
  ext <;> linarith

/-- The point `p` is inside the triangle `x y z` or on its side `z x`, and there is a point `v` beyond this side. Then `p` is not on the boundary of the shadow. -/
theorem not_weak_of_side {x y z v p q : ℝ × ℝ} (h1 : 0 < orient x y p) (h2 : 0 < orient y z p) (h3 : 0 ≤ orient z x p) (h4 : orient z x v < 0)
    (hx : 0 ≤ orient p q x) (hy : 0 ≤ orient p q y) (hz : 0 ≤ orient p q z) (hv : 0 ≤ orient p q v) : p = q := by
  have k : orient y z p * orient p q x + orient z x p * orient p q y + orient x y p * orient p q z = 0 := by
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have s : 0 < orient z x y := by
    have : orient z x y = orient x y p + orient y z p + orient z x p := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have k1 := mul_nonneg h2.le hx
  have k2 := mul_nonneg h3 hy
  have k3 := mul_nonneg h1.le hz
  have zx : orient p q x = 0 := (mul_eq_zero.1 (by linarith : orient y z p * orient p q x = 0)).resolve_left h2.ne'
  have zz : orient p q z = 0 := (mul_eq_zero.1 (by linarith : orient x y p * orient p q z = 0)).resolve_left h1.ne'
  have c : orient z x y * orient p q v = orient x y v * orient p q z + orient y z v * orient p q x + orient z x v * orient p q y := by
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  rw [zx, zz] at c
  have k4 := mul_nonneg s.le hv
  have k5 := mul_nonneg (neg_nonneg.2 h4.le) hy
  exact eq_of_vanish s zz zx ((mul_eq_zero.1 (by linarith : -orient z x v * orient p q y = 0)).resolve_left (neg_pos.2 h4).ne')

/-- The point `p` is on the line `x z`, between `x` and `z`, with points on both sides. -/
theorem not_weak_of_between {x z y v p q : ℝ × ℝ} {s : ℝ} (s0 : 0 < s) (s1 : s < 1) (hp : p = (1 - s) • x + s • z) (h1 : 0 < orient x z y)
    (h2 : orient x z v < 0) (hx : 0 ≤ orient p q x) (hz : 0 ≤ orient p q z) (hy : 0 ≤ orient p q y) (hv : 0 ≤ orient p q v) : p = q := by
  have k : (1 - s) * orient p q x + s * orient p q z = 0 := by
    rw [hp]; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have k1 := mul_nonneg (sub_nonneg.2 s1.le) hx
  have k2 := mul_nonneg s0.le hz
  have zx : orient p q x = 0 := (mul_eq_zero.1 (by linarith : (1 - s) * orient p q x = 0)).resolve_left (sub_pos.2 s1).ne'
  have zy : orient p q z = 0 := (mul_eq_zero.1 (by linarith : s * orient p q z = 0)).resolve_left s0.ne'
  have c : orient x z y * orient p q v = orient z y v * orient p q x + orient y x v * orient p q z + orient x z v * orient p q y := by
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  rw [zx, zy] at c
  have k3 := mul_nonneg h1.le hv
  have k4 := mul_nonneg (neg_nonneg.2 h2.le) hy
  exact eq_of_vanish h1 zx zy ((mul_eq_zero.1 (by linarith : -orient x z v * orient p q y = 0)).resolve_left (neg_pos.2 h2).ne')

/-! ## The view -/

section
variable {n : ℕ} (h : Fin n → ℝ) (P Y : Fin n → ℝ × ℝ) (D : Fin n → ℝ) (m m' : Fin n)

/-- The vertex `i` is on the boundary of the shadow, together with another one. If a point is on the line through them, then it is not on the wrong side after the tilt. -/
def Seen (i : Fin n) : Prop :=
  ∃ j, j ≠ i ∧ j ≠ m' ∧ ∀ k, 0 < orient (Y i) (Y j) (Y k) ∨ orient (Y i) (Y j) (Y k) = 0 ∧
    0 ≤ (h m' - h m) * ((h j - h i) * det2 (P k - P i) (Y m) - (h k - h i) * det2 (P j - P i) (Y m))

/-- The vertex `i` is at most as high as `j`. In case of a tie, this is so after the tilt. -/
def Below (i j : Fin n) : Prop := D i < D j ∨ D i = D j ∧ (h m' - h m) * dot (P i) (Y m) ≤ (h m' - h m) * dot (P j) (Y m)

/-- The vertices `x`, `z` are at most as high as `y`, `t`, or the other way around. -/
def Alternate (t x y z : Fin n) : Prop :=
  Below h P Y D m m' x y ∧ Below h P Y D m m' x t ∧ Below h P Y D m m' z y ∧ Below h P Y D m m' z t ∨
    Below h P Y D m m' y x ∧ Below h P Y D m m' t x ∧ Below h P Y D m m' y z ∧ Below h P Y D m m' t z

variable {h P Y D m m'}

theorem Seen.weak {i : Fin n} (hi : Seen h P Y m m' i) : ∃ j, j ≠ i ∧ j ≠ m' ∧ ∀ k, 0 ≤ orient (Y i) (Y j) (Y k) := by
  obtain ⟨j, h1, h2, h3⟩ := hi
  exact ⟨j, h1, h2, fun k => (h3 k).elim le_of_lt fun h => h.1.ge⟩

theorem Below.le {i j : Fin n} (hi : Below h P Y D m m' i j) : D i ≤ D j := hi.elim le_of_lt fun h => h.1.le

/-- **Three vertices around a corner, for a view that is tilted toward the tip `o`.** There are vertices on both sides of the line from the tip to the edge. -/
theorem fan_tip (hn : 3 < n) {g d : ℝ × ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hY : ∀ i, Y i = P i - h i • g) (hD : ∀ i, D i = κ * (h i + g.1 * (P i).1 + g.2 * (P i).2))
    (hcol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Minimality.cross (pt (h j) (P j) - pt (h i) (P i)) (pt (h k) (P k) - pt (h i) (P i)) ≠ 0)
    (hinj : Function.Injective fun i => pt (h i) (P i)) (o t j1 j2 : Fin n) (hm : m ≠ m') (hmm : Y m = Y m') (ht : t ≠ m') (ho : Y o = 0)
    (h1 : 0 < det2 (Y m) (Y j1)) (h2 : det2 (Y m) (Y j2) < 0)
    (hd : ∀ i, i ≠ t → 0 < det2 d (Y i - Y t) ∨ t = m ∧ i = m')
    (hN : ¬ HasInwardMotion (Finset.univ.image fun i => pt (h i) (P i))) :
    ∃ x y z, x ≠ t ∧ y ≠ t ∧ z ≠ t ∧ x ≠ m' ∧ y ≠ m' ∧ z ≠ m' ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      Seen h P Y m m' x ∧ Seen h P Y m m' y ∧ Seen h P Y m m' z ∧
      0 ≤ orient (Y t) (Y x) (Y y) ∧ 0 ≤ orient (Y t) (Y y) (Y z) ∧ 0 ≤ orient (Y t) (Y x) (Y z) ∧ Alternate h P Y D m m' t x y z := by
  classical
  set q : Fin n → ℝ³ := fun i => pt (h i) (P i) with hq
  have mem : ∀ i, q i ∈ Finset.univ.image q := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have tr : ∀ i j k, Minimality.det3 (q j - q i) (q k - q i) (pt 1 g) = orient (Y i) (Y j) (Y k) := fun i j k => by
    rw [hq, MinimalityExtra.SliceMirror.det3_pt, hY, hY, hY]
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have ip : ∀ i s w, ⟪q i, pt s w⟫ = h i * s + (P i).1 * w.1 + (P i).2 * w.2 := fun i s w => by
    simp only [hq, pt, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  have dep : ∀ i, D i = κ * ⟪q i, pt 1 g⟫ := fun i => by rw [hD, ip]; ring
  obtain ⟨s, hs⟩ : ∃ s, s = h m' - h m := ⟨_, rfl⟩
  set c : ℝ³ := pt 0 ((1 / 2 : ℝ) • Y m) with hc
  -- the tilt
  have hv : -s • (c - q m) = (s * h m) • pt 1 g + (s / 2) • pt 0 (Y m) := by
    have e := hY m
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
    ext l
    fin_cases l
    · simp [hc, hq, pt]
    · simp [hc, hq, pt]; linear_combination (-s) * e1
    · simp [hc, hq, pt]; linear_combination (-s) * e2
  -- a line through the midpoint of the tip and the edge
  have dc : ∀ (y : ℝ³) i, Minimality.det3 y (q i - c) (pt 1 g) = det2 (y 1 - y 0 * g.1, y 2 - y 0 * g.2) (Y i - (1 / 2 : ℝ) • Y m) := fun y i => by
    rw [hY i]
    simp only [hq, hc, det3_expand, pt, det2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have inner : Inner (Finset.univ.image q) (pt 1 g) c := by
    intro y hy
    have k : ∀ i, 0 ≤ det2 (y 1 - y 0 * g.1, y 2 - y 0 * g.2) (Y i - (1 / 2 : ℝ) • Y m) := fun i => by rw [← dc]; exact hy _ (mem i)
    have k0 := k o
    have km := k m
    have k1 := k j1
    have k2 := k j2
    rw [ho] at k0
    obtain ⟨a, ha⟩ : ∃ a, a = y 1 - y 0 * g.1 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = y 2 - y 0 * g.2 := ⟨_, rfl⟩
    rw [← ha, ← hb] at k0 km k1 k2
    simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at k0 km k1 k2 h1 h2
    have z0 : a * (Y m).2 - b * (Y m).1 = 0 := by linarith only [km, k0]
    have k1' : 0 ≤ a * (Y j1).2 - b * (Y j1).1 := by linarith only [k1, km]
    have k2' : 0 ≤ a * (Y j2).2 - b * (Y j2).1 := by linarith
    have id : (a * (Y j1).2 - b * (Y j1).1) * ((Y m).1 * (Y j2).2 - (Y m).2 * (Y j2).1) =
        (a * (Y j2).2 - b * (Y j2).1) * ((Y m).1 * (Y j1).2 - (Y m).2 * (Y j1).1) := by
      linear_combination (-1 : ℝ) * ((Y j2).1 * (Y j1).2 - (Y j2).2 * (Y j1).1) * z0
    have l1 := mul_nonneg k1' (neg_nonneg.2 h2.le)
    have l2 := mul_nonneg k2' h1.le
    have z1 : a * (Y j1).2 - b * (Y j1).1 = 0 :=
      (mul_eq_zero.1 (by linarith only [id, l1,
        l2] : (a * (Y j1).2 - b * (Y j1).1) * -((Y m).1 * (Y j2).2 - (Y m).2 * (Y j2).1) = 0)).resolve_right (neg_pos.2 h2).ne'
    have a0 : a = 0 := (mul_eq_zero.1 (by linear_combination (-(Y j1).1) * z0 + (Y m).1 * z1 :
      a * ((Y m).1 * (Y j1).2 - (Y m).2 * (Y j1).1) = 0)).resolve_right h1.ne'
    have b0 : b = 0 := (mul_eq_zero.1 (by linear_combination (-(Y j1).2) * z0 + (Y m).2 * z1 :
      b * ((Y m).1 * (Y j1).2 - (Y m).2 * (Y j1).1) = 0)).resolve_right h1.ne'
    have y1 : y 1 = y 0 * g.1 := by linarith only [ha, a0]
    have y2 : y 2 = y 0 * g.2 := by linarith only [hb, b0]
    ext l
    fin_cases l
    · simp [cross, pt]; linear_combination g.2 * y1 - g.1 * y2
    · simp [cross, pt]; linear_combination y2
    · simp [cross, pt]; linear_combination -y1
  have hcm : Minimality.cross (q m - c) (pt 1 g) ≠ 0 := by
    intro e
    have k : Minimality.det3 (q m - c) (q j1 - c) (pt 1 g) = 0 := cross_symm' e _
    have e' : Minimality.det3 (q m - c) (q j1 - c) (pt 1 g) = 1 / 2 * det2 (Y m) (Y j1) := by
      rw [hY m, hY j1]
      have e := hY m
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
      simp only [hq, hc, det3_expand, pt, det2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, e1, e2]
      ring
    rw [e'] at k; linarith
  have card : (Finset.univ.image q).card = n := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨x, hx, y, hy, z, hz, a1, a2, a3, b1, b2, b3, c1, c2, c3, w1, w2, w3, o1, o2, o3, -, hh⟩ :=
    fan_of_edgeView_tilt (V := Finset.univ.image q) (u := pt 1 g) (m := q m) (m' := q m') (t := q t) (d := pt 0 d) (s := s) (c := c)
      (by
        intro x hx y hy z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
        exact fun e1 e2 e3 => hcol i j k (fun e => e1 (by rw [e])) (fun e => e2 (by rw [e])) (fun e => e3 (by rw [e])))
      (by rw [card]; exact hn)
      (mem m) (mem m') (fun e => hm (hinj e))
      (by
        rw [hY, hY] at hmm
        have e1 := congrArg Prod.fst hmm
        have e2 := congrArg Prod.snd hmm
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
        ext l
        fin_cases l <;> simp [hq, pt, hs] <;> linarith)
      inner hcm (mem t) (fun e => ht (hinj e))
      (by
        intro z hz hzt
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
        refine (hd i fun e => hzt (by rw [e])).imp (fun h' => h'.trans_eq ?_) fun e => ⟨by rw [e.1], by rw [e.2]⟩
        rw [hY, hY]
        simp only [hq, det3_expand, pt, det2, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring) hN
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hz
  rw [hv] at w1 w2 w3 hh
  have wk : ∀ i, Weak2 (Finset.univ.image q) (pt 1 g) ((s * h m) • pt 1 g + (s / 2) • pt 0 (Y m)) (q m') (q i) → Seen h P Y m m' i := by
    rintro i ⟨y, hy, e1, e2, e3⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨j, fun e => e1 (by rw [e]), fun e => e2 (by rw [e]), fun k => ?_⟩
    have := e3 _ (mem k)
    rw [tr] at this
    refine this.imp id fun ⟨f1, f2⟩ => ⟨f1, ?_⟩
    have lin : ∀ a b : ℝ³, Minimality.det3 a b ((s * h m) • pt 1 g + (s / 2) • pt 0 (Y m)) =
        s * h m * Minimality.det3 a b (pt 1 g) + s / 2 * Minimality.det3 a b (pt 0 (Y m)) := fun a b => by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [lin, tr, f1, hq, MinimalityExtra.SliceMirror.det3_pt] at f2
    rw [← hs]; linarith
  have le : ∀ i j, Le2 (pt 1 g) ((s * h m) • pt 1 g + (s / 2) • pt 0 (Y m)) (q i) (q j) → Below h P Y D m m' i j := by
    intro i j hl
    refine hl.imp (fun hl => ?_) fun ⟨f1, f2⟩ => ⟨?_, ?_⟩
    · rw [dep, dep]; exact mul_lt_mul_of_pos_left hl hκ
    · rw [dep, dep, f1]
    · rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, f1] at f2
      simp only [ip] at f2
      rw [← hs]; simp only [dot]; linarith
  rw [tr] at o1 o2 o3
  exact ⟨x, y, z, fun e => a1 (by rw [e]), fun e => a2 (by rw [e]), fun e => a3 (by rw [e]), fun e => b1 (by rw [e]), fun e => b2 (by rw [e]),
    fun e => b3 (by rw [e]), fun e => c1 (by rw [e]), fun e => c2 (by rw [e]), fun e => c3 (by rw [e]), wk _ w1, wk _ w2, wk _ w3, o1, o2, o3,
    hh.imp (fun ⟨g1, g2, g3, g4⟩ => ⟨le _ _ g1, le _ _ g2, le _ _ g3, le _ _ g4⟩) fun ⟨g1, g2, g3, g4⟩ => ⟨le _ _ g1, le _ _ g2, le _ _ g3, le _ _ g4⟩⟩

end

/-! ## Few vertices on the outline -/

/-- If only `a`, `b`, `c` can be on the outline with `t`, in this order, then their heights alternate. -/
theorem chain3 {Y : Fin 7 → ℝ × ℝ} {m' t : Fin 7} {S : Fin 7 → Prop} {Q : Fin 7 → Fin 7 → Fin 7 → Prop} (a b c : Fin 7)
    (hS : ∀ i, i ≠ t → i ≠ m' → S i → i = a ∨ i = b ∨ i = c)
    (ab : 0 < orient (Y t) (Y a) (Y b)) (ac : 0 < orient (Y t) (Y a) (Y c)) (bc : 0 < orient (Y t) (Y b) (Y c))
    (h : ∃ x y z, x ≠ t ∧ y ≠ t ∧ z ≠ t ∧ x ≠ m' ∧ y ≠ m' ∧ z ≠ m' ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ S x ∧ S y ∧ S z ∧
      0 ≤ orient (Y t) (Y x) (Y y) ∧ 0 ≤ orient (Y t) (Y y) (Y z) ∧ 0 ≤ orient (Y t) (Y x) (Y z) ∧ Q x y z) : Q a b c := by
  have fl : ∀ p q r, orient p r q = -orient p q r := fun p q r => by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  obtain ⟨x, y, z, x1, y1, z1, x2, y2, z2, xy, yz, xz, sx, sy, sz, o1, o2, o3, hq⟩ := h
  have ba := fl (Y t) (Y a) (Y b)
  have ca := fl (Y t) (Y a) (Y c)
  have cb := fl (Y t) (Y b) (Y c)
  rcases hS x x1 x2 sx with rfl | rfl | rfl <;> rcases hS y y1 y2 sy with rfl | rfl | rfl <;> rcases hS z z1 z2 sz with rfl | rfl | rfl <;>
    first
    | exact absurd rfl xy
    | exact absurd rfl yz
    | exact absurd rfl xz
    | exact hq
    | (exfalso; linarith)

/-- If only `a`, `b`, `c`, `d` can be on the outline with `t`, in this order, then the heights of three of them alternate with that of `t`. -/
theorem chain4 {Y : Fin 7 → ℝ × ℝ} {m' t : Fin 7} {S : Fin 7 → Prop} {Q : Fin 7 → Fin 7 → Fin 7 → Prop} (a b c d : Fin 7)
    (hS : ∀ i, i ≠ t → i ≠ m' → S i → i = a ∨ i = b ∨ i = c ∨ i = d)
    (ab : 0 < orient (Y t) (Y a) (Y b)) (ac : 0 < orient (Y t) (Y a) (Y c)) (ad : 0 < orient (Y t) (Y a) (Y d))
    (bc : S c → 0 < orient (Y t) (Y b) (Y c)) (bd : 0 < orient (Y t) (Y b) (Y d)) (cd : 0 < orient (Y t) (Y c) (Y d))
    (h : ∃ x y z, x ≠ t ∧ y ≠ t ∧ z ≠ t ∧ x ≠ m' ∧ y ≠ m' ∧ z ≠ m' ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ S x ∧ S y ∧ S z ∧
      0 ≤ orient (Y t) (Y x) (Y y) ∧ 0 ≤ orient (Y t) (Y y) (Y z) ∧ 0 ≤ orient (Y t) (Y x) (Y z) ∧ Q x y z) :
    Q a b c ∨ Q a b d ∨ Q a c d ∨ Q b c d := by
  have fl : ∀ p q r, orient p r q = -orient p q r := fun p q r => by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  obtain ⟨x, y, z, x1, y1, z1, x2, y2, z2, xy, yz, xz, sx, sy, sz, o1, o2, o3, hq⟩ := h
  have ba := fl (Y t) (Y a) (Y b)
  have ca := fl (Y t) (Y a) (Y c)
  have da := fl (Y t) (Y a) (Y d)
  have cb := fl (Y t) (Y b) (Y c)
  have db := fl (Y t) (Y b) (Y d)
  have dc := fl (Y t) (Y c) (Y d)
  rcases hS x x1 x2 sx with rfl | rfl | rfl | rfl <;> rcases hS y y1 y2 sy with rfl | rfl | rfl | rfl <;>
    rcases hS z z1 z2 sz with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl xy
    | exact absurd rfl yz
    | exact absurd rfl xz
    | exact Or.inl hq
    | exact Or.inr (Or.inl hq)
    | exact Or.inr (Or.inr (Or.inl hq))
    | exact Or.inr (Or.inr (Or.inr hq))
    | (exfalso; linarith)
    | (exfalso; have := bc sx; linarith)
    | (exfalso; have := bc sy; linarith)
    | (exfalso; have := bc sz; linarith)

end MinimalityExtra.TiltedView
