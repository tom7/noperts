module

public import MinimalityExtra.EdgeViewFan
public import MinimalityExtra.SliceMirror

/-!
# A view along a line through two vertices, in coordinates

`fan_plane` is `fan_of_edgeView` for points `pt (h i) (P i)` and a view `(1, g)`. The point `i` is seen at `Y i = P i - h i • g`, and its height is `D i` (up to a positive factor).
-/

@[expose] public section

namespace MinimalityExtra.EdgeViewPlane

open scoped RealInnerProductSpace
open Minimality hiding pt
open Minimality.EdgeShadow Minimality.EdgeViewFan
open MinimalityExtra.SliceMirror (pt det2 orient)

variable {V : Finset ℝ³} {u c p m : ℝ³}

/-! ## Inner points -/

theorem det3_add_mid (y a b c' u : ℝ³) : Minimality.det3 y (a - c') u = Minimality.det3 y (a - b) u + Minimality.det3 y (b - c') u := by
  simp only [det3_expand, PiLp.sub_apply]; ring

/-- The mean of the vertices is inside. -/
theorem inner_mean {p q r : ℝ³} (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V) (h : Minimality.det3 (q - p) (r - p) u ≠ 0) :
    Inner V u ((V.card : ℝ)⁻¹ • ∑ z ∈ V, z) := by
  intro y hy
  set c := (V.card : ℝ)⁻¹ • ∑ z ∈ V, z with hc
  have n0 : (V.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨p, hp⟩).ne'
  have lin : ∀ x : ℝ³, Minimality.det3 y x u = -⟪Minimality.cross y u, x⟫ := fun x => by rw [← det3_eq]; simp only [det3_expand]; ring
  have sum0 : ∑ z ∈ V, Minimality.det3 y (z - c) u = 0 := by
    have : ∑ z ∈ V, (z - c) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hc, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ n0, one_smul, sub_self]
    simp only [lin]
    rw [Finset.sum_neg_distrib, ← inner_sum, this, inner_zero_right, neg_zero]
  have z0 := (Finset.sum_eq_zero_iff_of_nonneg hy).1 sum0
  have e : ∀ a ∈ V, ⟪Minimality.cross y u, a - p⟫ = 0 := fun a ha => by
    have h1 := z0 a ha
    have h2 := z0 p hp
    rw [lin] at h1 h2
    have : a - p = (a - c) - (p - c) := by abel
    rw [this, inner_sub_right]; linarith
  obtain ⟨α, β, γ, hv⟩ := exists_coords h (Minimality.cross y u)
  have uu : ⟪Minimality.cross y u, u⟫ = 0 := by rw [← det3_eq]; simp only [det3_expand]; ring
  have : ⟪Minimality.cross y u, Minimality.cross y u⟫ = 0 := by
    nth_rewrite 2 [hv]
    simp only [inner_add_right, real_inner_smul_right, e q hq, e r hr, uu]; ring
  exact inner_self_eq_zero.1 this

/-- A point between a vertex and an inner point is inside. -/
theorem _root_.Minimality.EdgeViewFan.Inner.toward (h : Inner V u c) (hp : p ∈ V) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) :
    Inner V u (p + η • (c - p)) := by
  intro y hy
  have a := hy p hp
  have e1 : Minimality.det3 y (p - (p + η • (c - p))) u = η * Minimality.det3 y (p - c) u := by
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e1] at a
  have a' := nonneg_of_mul_nonneg_right a h0
  refine h y fun z hz => ?_
  have b := hy z hz
  have e2 : Minimality.det3 y (z - (p + η • (c - p))) u = Minimality.det3 y (z - c) u - (1 - η) * Minimality.det3 y (p - c) u := by
    simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e2] at b
  have := mul_nonneg (sub_nonneg.2 h1) a'
  linarith

/-- An inner point whose image is not that of `m`. -/
theorem exists_inner {p q r : ℝ³} (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V) (h : Minimality.det3 (q - p) (r - p) u ≠ 0) (m : ℝ³) :
    ∃ c, Inner V u c ∧ Minimality.cross (m - c) u ≠ 0 := by
  have hI := inner_mean hp hq hr h
  set c := (V.card : ℝ)⁻¹ • ∑ z ∈ V, z
  by_cases hm : Minimality.cross (m - c) u = 0
  · obtain ⟨a, ha, hac⟩ : ∃ a ∈ V, Minimality.cross (a - c) u ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have k := cross_symm' (hcon p hp)
      have e : Minimality.det3 (q - p) (r - p) u = Minimality.det3 (q - c) (r - p) u - Minimality.det3 (p - c) (r - p) u := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      rw [e, cross_symm' (hcon q hq), k, sub_self] at h
      exact h rfl
    refine ⟨_, hI.toward ha (η := 1 / 2) (by norm_num) (by norm_num), fun h0 => hac ?_⟩
    have e : Minimality.cross (a - c) u = (2 : ℝ) • Minimality.cross (m - c) u - (2 : ℝ) • Minimality.cross (m - (a + (1 / 2 : ℝ) • (c - a))) u := by
      ext i; fin_cases i <;> simp <;> ring
    rw [e, hm, h0]; simp
  · exact ⟨c, hI, hm⟩

/-! ## Coordinates -/

/-- **Three vertices around a corner, in coordinates.** -/
theorem fan_plane {n : ℕ} (hn : 3 < n) {h : Fin n → ℝ} {P Y : Fin n → ℝ × ℝ} {g d : ℝ × ℝ} {D : Fin n → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hY : ∀ i, Y i = P i - h i • g) (hD : ∀ i, D i = κ * (h i + g.1 * (P i).1 + g.2 * (P i).2))
    (hcol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Minimality.cross (pt (h j) (P j) - pt (h i) (P i)) (pt (h k) (P k) - pt (h i) (P i)) ≠ 0)
    (hinj : Function.Injective fun i => pt (h i) (P i)) {m m' t : Fin n} (hm : m ≠ m') (hmm : Y m = Y m') (ht : t ≠ m')
    (hd : ∀ i, i ≠ t → 0 < det2 d (Y i - Y t) ∨ t = m ∧ i = m') (h3 : ∃ i j k, orient (Y i) (Y j) (Y k) ≠ 0)
    (hN : ¬ HasInwardMotion (Finset.univ.image fun i => pt (h i) (P i))) :
    ∃ x y z, x ≠ t ∧ y ≠ t ∧ z ≠ t ∧ x ≠ m' ∧ y ≠ m' ∧ z ≠ m' ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      (∀ i, i = x ∨ i = y ∨ i = z → ∃ j, j ≠ i ∧ j ≠ m' ∧ ∀ k, 0 ≤ orient (Y i) (Y j) (Y k)) ∧
      0 ≤ orient (Y t) (Y x) (Y y) ∧ 0 ≤ orient (Y t) (Y y) (Y z) ∧ 0 ≤ orient (Y t) (Y x) (Y z) ∧ 0 ≤ orient (Y x) (Y y) (Y z) ∧
      ((D x ≤ D y ∧ D x ≤ D t ∧ D z ≤ D y ∧ D z ≤ D t) ∨ (D y ≤ D x ∧ D t ≤ D x ∧ D y ≤ D z ∧ D t ≤ D z)) := by
  classical
  set q : Fin n → ℝ³ := fun i => pt (h i) (P i) with hq
  have mem : ∀ i, q i ∈ Finset.univ.image q := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have tr : ∀ i j k, Minimality.det3 (q j - q i) (q k - q i) (pt 1 g) = orient (Y i) (Y j) (Y k) := fun i j k => by
    rw [hq, MinimalityExtra.SliceMirror.det3_pt, hY, hY, hY]
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have dep : ∀ i, D i = κ * ⟪q i, pt 1 g⟫ := fun i => by
    rw [hD]; congr 1
    simp only [hq, pt, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  have le : ∀ {v i j}, Le2 (pt 1 g) v (q i) (q j) → D i ≤ D j := fun {v i j} hl => by
    rw [dep, dep]; exact mul_le_mul_of_nonneg_left hl.le hκ.le
  obtain ⟨i, j, k, hijk⟩ := h3
  obtain ⟨c, hc, hcm⟩ := exists_inner (mem i) (mem j) (mem k) (u := pt 1 g) (by rwa [tr]) (q m)
  obtain ⟨x, hx, y, hy, z, hz, a1, a2, a3, b1, b2, b3, c1, c2, c3, w1, w2, w3, o1, o2, o3, o4, hh⟩ :=
    fan_of_edgeView (V := Finset.univ.image q) (u := pt 1 g) (m := q m) (m' := q m') (t := q t) (d := pt 0 d) (s := h m' - h m) (c := c)
      (by
        intro x hx y hy z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
        exact fun e1 e2 e3 => hcol i j k (fun e => e1 (by rw [e])) (fun e => e2 (by rw [e])) (fun e => e3 (by rw [e])))
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; exact hn)
      (mem m) (mem m') (fun e => hm (hinj e))
      (by
        rw [hY, hY] at hmm
        have e1 := congrArg Prod.fst hmm
        have e2 := congrArg Prod.snd hmm
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
        ext l
        fin_cases l <;> simp [hq, pt] <;> linarith)
      hc hcm (mem t) (fun e => ht (hinj e))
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
  have wk : ∀ i, Weak (Finset.univ.image q) (pt 1 g) (q m') (q i) → ∃ j, j ≠ i ∧ j ≠ m' ∧ ∀ k, 0 ≤ orient (Y i) (Y j) (Y k) := by
    rintro i ⟨y, hy, e1, e2, e3⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨j, fun e => e1 (by rw [e]), fun e => e2 (by rw [e]), fun k => by rw [← tr]; exact e3 _ (mem k)⟩
  rw [tr] at o1 o2 o3 o4
  refine ⟨x, y, z, fun e => a1 (by rw [e]), fun e => a2 (by rw [e]), fun e => a3 (by rw [e]), fun e => b1 (by rw [e]), fun e => b2 (by rw [e]),
    fun e => b3 (by rw [e]), fun e => c1 (by rw [e]), fun e => c2 (by rw [e]), fun e => c3 (by rw [e]), ?_, o1, o2, o3, o4, ?_⟩
  · rintro i (rfl | rfl | rfl)
    · exact wk _ w1
    · exact wk _ w2
    · exact wk _ w3
  · exact hh.imp (fun ⟨g1, g2, g3, g4⟩ => ⟨le g1, le g2, le g3, le g4⟩) fun ⟨g1, g2, g3, g4⟩ => ⟨le g1, le g2, le g3, le g4⟩

/-- **A point inside a quadrilateral is not on the boundary of the shadow.** The point `p` is strictly to the left of the four sides, and the diagonal `a c` separates `b` and `e`. -/
theorem not_weak_of_quad {a b c e p q : ℝ × ℝ} (h1 : 0 < orient a b c) (h2 : 0 < orient a c e) (s1 : 0 < orient a b p) (s2 : 0 < orient b c p)
    (s3 : 0 < orient c e p) (s4 : 0 < orient e a p) (ha : 0 ≤ orient p q a) (hb : 0 ≤ orient p q b) (hc : 0 ≤ orient p q c)
    (he : 0 ≤ orient p q e) : p = q := by
  -- the function `orient p q` vanishes at three points that are not on a line
  have fin : ∀ x y z, 0 < orient x y z → orient p q x = 0 → orient p q y = 0 → orient p q z = 0 → p = q := by
    intro x y z h hx hy hz
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at h hx hy hz
    have e1 : ((y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)) * (q.1 - p.1) = 0 := by
      linear_combination (y.1 - x.1) * (hz - hx) - (z.1 - x.1) * (hy - hx)
    have e2 : ((y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)) * (q.2 - p.2) = 0 := by
      linear_combination (y.2 - x.2) * (hz - hx) - (z.2 - x.2) * (hy - hx)
    have g1 := (mul_eq_zero.1 e1).resolve_left h.ne'
    have g2 := (mul_eq_zero.1 e2).resolve_left h.ne'
    ext <;> linarith
  have bary : ∀ x y z, orient y z p * orient p q x + orient z x p * orient p q y + orient x y p * orient p q z = 0 := by
    intro x y z; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have z0 : ∀ {s t : ℝ}, 0 < s → s * t = 0 → t = 0 := fun hs h => (mul_eq_zero.1 h).resolve_left hs.ne'
  have flip : orient a c p = -orient c a p := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  rcases lt_trichotomy 0 (orient c a p) with g | g | g
  · have k := bary a b c
    have k1 := mul_nonneg s2.le ha
    have k2 := mul_nonneg g.le hb
    have k3 := mul_nonneg s1.le hc
    exact fin a b c h1 (z0 s2 (by linarith)) (z0 g (by linarith)) (z0 s1 (by linarith))
  · have k := bary a b c
    have k' := bary a c e
    rw [← g] at k
    rw [flip, ← g] at k'
    have k1 := mul_nonneg s2.le ha
    have k3 := mul_nonneg s1.le hc
    have za : orient p q a = 0 := z0 s2 (by linarith)
    have zc : orient p q c = 0 := z0 s1 (by linarith)
    -- `b` and `e` are on different sides of the diagonal
    have cr : orient a c e * orient p q b + orient a b c * orient p q e =
        (orient a c e + orient a b c) * orient p q a + (orient p q c - orient p q a) * (orient a b e) := by
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    rw [za, zc] at cr
    have k4 := mul_nonneg h2.le hb
    have k5 := mul_nonneg h1.le he
    exact fin a b c h1 za (z0 h2 (by linarith)) zc
  · have k := bary a c e
    have g' : 0 < orient a c p := by rw [flip]; linarith
    have k1 := mul_nonneg s3.le ha
    have k2 := mul_nonneg s4.le hc
    have k3 := mul_nonneg g'.le he
    exact fin a c e h2 (z0 s3 (by linarith)) (z0 s4 (by linarith)) (z0 g' (by linarith))

end MinimalityExtra.EdgeViewPlane
