module

public import MinimalityExtra.SliceMirror
public import MinimalityExtra.Simplicial.Types
public import MinimalityExtra.ThreefoldNormalForm

/-!
# Type 34 with a mirror

A solid of type 34 with a mirror has three vertices `T` (the apex of the cap), `B0`, `A0` on the
mirror plane and two pairs of swapped vertices `B1, B2` and `A1, A2`. Its section by the mirror
plane, `T, B0, pA, A0, pB` (with `pB`, `pA` the middles of the two pairs), is a strictly convex
pentagon in this order (`pentagon_of_type34`). So if the solid is not locally Rupert then
`⟪B0 - T, d⟫ ≤ 0` for every `d` in the two corner cones of this pentagon at `pB` and `pA`
(`not_locallyRupert_cone`, and in a solid's own coordinates `not_locallyRupert_of_mirror`).
-/

@[expose] public section

namespace MinimalityExtra.SliceMirror

open scoped RealInnerProductSpace
open Minimality Simplicial MinimalityExtra.ThreefoldNormalForm

/-- The seven points in the labelling of type 34 (`Simplicial.faces 4`): `B0`, `(±b, pB)`, `A0`,
`(±α, pA)`, `T`. Point `k + 3` is opposite to point `k`, and point `6` is the apex. -/
noncomputable def mirrorLabel (T B0 A0 pB pA : ℝ × ℝ) (b α : ℝ) : Fin 7 → ℝ³ :=
  ![pt 0 B0, pt b pB, pt (-b) pB, pt 0 A0, pt α pA, pt (-α) pA, pt 0 T]

/-- Reflection of the plane. -/
def refl (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)

theorem orient_refl (a b c : ℝ × ℝ) : orient (refl a) (refl b) (refl c) = -orient a b c := by
  simp only [orient, det2, refl, Prod.fst_sub, Prod.snd_sub]; ring

/-- `T, B0, pA, A0, pB` is a strictly convex pentagon in this order, turning left or right. -/
def EitherPentagon (T B0 pA A0 pB : ℝ × ℝ) : Prop :=
  Pentagon T B0 pA A0 pB ∨ Pentagon (refl T) (refl B0) (refl pA) (refl A0) (refl pB)

theorem det4_pt (x0 x1 x2 x3 : ℝ) (p0 p1 p2 p3 : ℝ × ℝ) :
    det4 (pt x0 p0) (pt x1 p1) (pt x2 p2) (pt x3 p3) =
      (x1 - x0) * orient p0 p2 p3 - (x2 - x0) * orient p0 p1 p3 + (x3 - x0) * orient p0 p1 p2 := by
  simp only [det4, pt, orient, det2, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial, Prod.fst_sub, Prod.snd_sub]
  simp
  ring

/-- **The section of a type 34 solid with a mirror is a convex pentagon.** It turns left if `b > 0`
and right if `b < 0`, and the chord ends `4`, `1` lie on opposite sides of the mirror. -/
theorem pentagon_of_type34 {T B0 A0 pB pA : ℝ × ℝ} {b α : ℝ}
    (h : OrientedFaces 4 (mirrorLabel T B0 A0 pB pA b α)) :
    α * b < 0 ∧ ((0 < b ∧ Pentagon T B0 pA A0 pB) ∨
      (b < 0 ∧ Pentagon (refl T) (refl B0) (refl pA) (refl A0) (refl pB))) := by
  have f : ∀ i j k l : Fin 7, (i, j, k) ∈ faces 4 → l ≠ i → l ≠ j → l ≠ k →
      0 < det4 (mirrorLabel T B0 A0 pB pA b α i) (mirrorLabel T B0 A0 pB pA b α j)
        (mirrorLabel T B0 A0 pB pA b α k) (mirrorLabel T B0 A0 pB pA b α l) :=
    fun i j k l hm h1 h2 h3 => h (i, j, k) hm l h1 h2 h3
  have a3 := f 0 6 1 3 (by decide) (by decide) (by decide) (by decide)
  have a4 := f 0 6 1 4 (by decide) (by decide) (by decide) (by decide)
  have a5 := f 0 6 1 5 (by decide) (by decide) (by decide) (by decide)
  have b0 := f 1 6 2 0 (by decide) (by decide) (by decide) (by decide)
  have b3 := f 1 6 2 3 (by decide) (by decide) (by decide) (by decide)
  have b4 := f 1 6 2 4 (by decide) (by decide) (by decide) (by decide)
  have c0 := f 1 2 3 0 (by decide) (by decide) (by decide) (by decide)
  have d1 := f 0 5 4 1 (by decide) (by decide) (by decide) (by decide)
  have d3 := f 0 5 4 3 (by decide) (by decide) (by decide) (by decide)
  have d6 := f 0 5 4 6 (by decide) (by decide) (by decide) (by decide)
  have e1 := f 3 4 5 1 (by decide) (by decide) (by decide) (by decide)
  have e6 := f 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  simp only [mirrorLabel, Matrix.cons_val, det4_pt] at a3 a4 a5 b0 b3 b4 c0 d1 d3 d6 e1 e6
  -- the orientations of the ten triples of the pentagon
  have n013 : 0 < b * orient T B0 A0 := by
    refine lt_of_lt_of_eq a3 ?_
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have n012 : 0 < b * orient T B0 pA := by
    have : 0 < 2 * (b * orient T B0 pA) := by
      refine lt_of_lt_of_eq (add_pos a4 a5) ?_
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have n014 : 0 < b * orient T B0 pB := by
    have : 0 < 2 * (b * orient T B0 pB) := by
      refine lt_of_lt_of_eq b0 ?_
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have n034 : 0 < b * orient T A0 pB := by
    have : 0 < 2 * (b * orient T A0 pB) := by
      refine lt_of_lt_of_eq b3 ?_
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have n024 : 0 < b * orient T pA pB := by
    have : 0 < 2 * (b * orient T pA pB) := by
      refine lt_of_lt_of_eq b4 ?_
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have n134 : 0 < b * orient B0 A0 pB := by
    have : 0 < 2 * (b * orient B0 A0 pB) := by
      refine lt_of_lt_of_eq c0 ?_
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have m012 : 0 < -α * orient T B0 pA := by
    have : 0 < 2 * (-α * orient T B0 pA) := by
      refine lt_of_lt_of_eq d6 ?_
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have m123 : 0 < -α * orient B0 pA A0 := by
    have : 0 < 2 * (-α * orient B0 pA A0) := by
      refine lt_of_lt_of_eq d3 ?_
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have m124 : 0 < -α * orient B0 pA pB := by
    have : 0 < 2 * (-α * orient B0 pA pB) := by
      refine lt_of_lt_of_eq d1 ?_
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have m023 : 0 < -α * orient T pA A0 := by
    have : 0 < 2 * (-α * orient T pA A0) := by
      refine lt_of_lt_of_eq e6 ?_
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have m234 : 0 < -α * orient pA A0 pB := by
    have : 0 < 2 * (-α * orient pA A0 pB) := by
      refine lt_of_lt_of_eq e1 ?_
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have hαb : α * b < 0 := by
    have h1 := mul_pos n012 m012
    have h2 : 0 < -(α * b) * orient T B0 pA ^ 2 := lt_of_lt_of_eq h1 (by ring)
    have := pos_of_mul_pos_left h2 (sq_nonneg _)
    linarith
  -- so `b` and `-α` have the same sign
  have flip : ∀ X : ℝ, 0 < -α * X → 0 < b * X := by
    intro X hX
    have h1 : 0 < -(α * b) * (b * X) := by
      have := mul_pos hX (mul_self_pos.2 (show b ≠ 0 by rintro rfl; simp at hαb))
      exact lt_of_lt_of_eq this (by ring)
    exact pos_of_mul_pos_right h1 (by linarith)
  have n123 := flip _ m123
  have n124 := flip _ m124
  have n023 := flip _ m023
  have n234 := flip _ m234
  refine ⟨hαb, ?_⟩
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have g : ∀ X : ℝ, 0 < b * X → 0 < -X := fun X hX =>
      pos_of_mul_pos_right (lt_of_lt_of_eq hX (show b * X = -b * -X by ring)) (by linarith)
    refine Or.inr ⟨hb, ?_⟩
    constructor <;> rw [orient_refl] <;> exact g _ (by assumption)
  · simp at hαb
  · have g : ∀ X : ℝ, 0 < b * X → 0 < X := fun X hX => pos_of_mul_pos_right hX hb.le
    refine Or.inl ⟨hb, ?_⟩
    constructor <;> exact g _ (by assumption)

open Classical in
/-- The solid with a mirror: its seven points. -/
noncomputable def mirrorSolid (T B0 A0 pB pA : ℝ × ℝ) (b α : ℝ) : Finset ℝ³ :=
  {pt 0 T, pt 0 B0, pt 0 A0, pt b pB, pt (-b) pB, pt α pA, pt (-α) pA}

open Classical in
theorem image_mirrorLabel (T B0 A0 pB pA : ℝ × ℝ) (b α : ℝ) :
    Finset.univ.image (mirrorLabel T B0 A0 pB pA b α) = mirrorSolid T B0 A0 pB pA b α := by
  ext y
  simp only [mirrorSolid, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, mirrorLabel,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, eq_comm (b := y)]
  tauto

/-- The left-turning case of `not_locallyRupert_cone`. -/
theorem cone_of_pentagon {T B0 pA A0 pB d : ℝ × ℝ} {b α : ℝ} (hP : Pentagon T B0 pA A0 pB)
    (hb : b ≠ 0) (hα : α ≠ 0) (hN : ¬ IsLocallyRupert (mirrorSolid T B0 A0 pB pA b α))
    {s1 s2 t1 t2 : ℝ} (s1n : 0 ≤ s1) (s2n : 0 ≤ s2) (t1n : 0 ≤ t1) (t2n : 0 ≤ t2)
    (hs : d = s1 • (pB - T) + s2 • (pB - A0)) (ht : d = t1 • (B0 - pA) + t2 • (A0 - pA)) :
    (B0.1 - T.1) * d.1 + (B0.2 - T.2) * d.2 ≤ 0 := by
  classical
  by_contra hr
  push Not at hr
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := hP
  -- push `d` into the interior along `pB - pA`
  obtain ⟨r, hrdef⟩ : ∃ r, r = (B0.1 - T.1) * (pB.1 - pA.1) + (B0.2 - T.2) * (pB.2 - pA.2) :=
    ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = (B0.1 - T.1) * d.1 + (B0.2 - T.2) * d.2 := ⟨_, rfl⟩
  rw [← hcdef] at hr
  obtain ⟨ε, hε, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < c + ε * r := by
    refine ⟨c / (|r| + 1), div_pos hr (by positivity), ?_⟩
    have h1 : c / (|r| + 1) * |r| < c := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith only [hr]
    have h2 : -(c / (|r| + 1) * |r|) ≤ c / (|r| + 1) * r := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le r) (div_pos hr (by positivity)).le
    linarith
  -- the corner determinants
  have k1 : 0 < det2 (pA - B0) (A0 - pA) := by
    refine lt_of_lt_of_eq h123 ?_
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have k2 : 0 < det2 (pB - T) (pB - A0) := by
    refine lt_of_lt_of_eq h034 ?_
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have p1 : 0 < det2 (pA - B0) (pB - pA) := by
    refine lt_of_lt_of_eq h124 ?_
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have p2 : 0 < det2 (A0 - pA) (pB - pA) := by
    refine lt_of_lt_of_eq h234 ?_
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]
  have p3 : det2 (pB - A0) (pB - pA) < 0 := by
    refine neg_pos.1 (lt_of_lt_of_eq h234 ?_)
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have p4 : 0 < det2 (pB - T) (pB - pA) := by
    refine lt_of_lt_of_eq h024 ?_
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have lin : ∀ u : ℝ × ℝ, det2 u (d + ε • (pB - pA)) = det2 u d + ε * det2 u (pB - pA) := by
    intro u
    simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have two : ∀ u v w : ℝ × ℝ, ∀ x y : ℝ, det2 u (x • v + y • w) = x * det2 u v + y * det2 u w := by
    intro u v w x y
    simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have self : ∀ u : ℝ × ℝ, det2 u u = 0 := by intro u; simp only [det2]; ring
  have swp : ∀ u v : ℝ × ℝ, det2 u v = -det2 v u := by intro u v; simp only [det2]; ring
  have hd : Tilt T B0 pA A0 pB (d + ε • (pB - pA)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have q : det2 (pA - B0) (B0 - pA) = 0 := by simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
      rw [lin, ht, two, q]
      linarith only [mul_nonneg t2n k1.le, mul_pos hε p1]
    · have q : det2 (A0 - pA) (B0 - pA) = det2 (pA - B0) (A0 - pA) := by
        simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
      rw [lin, ht, two, q, self]
      linarith only [mul_nonneg t1n k1.le, mul_pos hε p2]
    · rw [lin, hs, two, self, swp (pB - A0) (pB - T)]
      linarith only [mul_nonneg s1n k2.le, mul_pos hε (neg_pos.2 p3)]
    · rw [lin, hs, two, self]
      linarith only [mul_nonneg s2n k2.le, mul_pos hε p4]
    · refine lt_of_lt_of_eq hεr ?_
      simp only [hcdef, hrdef, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
      ring
  refine hN ?_
  have := isLocallyRupert_mirror ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ hd
    (abs_pos.2 hα) (abs_pos.2 hb)
  refine (congrArg IsLocallyRupert ?_).mp this
  ext y
  simp only [mirrorSolid, Finset.mem_insert, Finset.mem_singleton]
  rcases abs_choice α with h | h <;> rcases abs_choice b with h' | h' <;> rw [h, h'] <;>
    (try simp only [neg_neg]) <;> simp only [or_comm, or_left_comm]

/-- Reflecting the mirror plane, a reflection of space. -/
noncomputable def reflSpace : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 3 => if i = 2 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem reflSpace_pt (x : ℝ) (p : ℝ × ℝ) : reflSpace (pt x p) = pt x (refl p) := by
  ext i
  fin_cases i <;> simp [reflSpace, pt, refl]

open Classical in
theorem image_reflSpace (T B0 A0 pB pA : ℝ × ℝ) (b α : ℝ) :
    (mirrorSolid T B0 A0 pB pA b α).image (fun x => (0 : ℝ³) + (1 : ℝ) • reflSpace x) =
      mirrorSolid (refl T) (refl B0) (refl A0) (refl pB) (refl pA) b α := by
  simp only [mirrorSolid, Finset.image_insert, Finset.image_singleton, zero_add, one_smul,
    reflSpace_pt]

/-- **A mirror-symmetric solid that is not locally Rupert.** If `T, B0, pA, A0, pB` is a convex
pentagon in either orientation, then for all nonzero half widths: every `d` in both of the cones
`cone (pB - T, pB - A0)` and `cone (B0 - pA, A0 - pA)` has `⟪B0 - T, d⟫ ≤ 0`. -/
theorem not_locallyRupert_cone {T B0 pA A0 pB d : ℝ × ℝ} {b α : ℝ}
    (hP : EitherPentagon T B0 pA A0 pB) (hb : b ≠ 0) (hα : α ≠ 0)
    (hN : ¬ IsLocallyRupert (mirrorSolid T B0 A0 pB pA b α))
    {s1 s2 t1 t2 : ℝ} (s1n : 0 ≤ s1) (s2n : 0 ≤ s2) (t1n : 0 ≤ t1) (t2n : 0 ≤ t2)
    (hs : d = s1 • (pB - T) + s2 • (pB - A0)) (ht : d = t1 • (B0 - pA) + t2 • (A0 - pA)) :
    (B0.1 - T.1) * d.1 + (B0.2 - T.2) * d.2 ≤ 0 := by
  classical
  rcases hP with hP | hP
  · exact cone_of_pentagon hP hb hα hN s1n s2n t1n t2n hs ht
  · have hN' : ¬ IsLocallyRupert
        (mirrorSolid (refl T) (refl B0) (refl A0) (refl pB) (refl pA) b α) := by
      intro h
      refine hN ?_
      have := isLocallyRupert_image_isometry reflSpace (r := 1) one_ne_zero 0 h
      rw [image_reflSpace] at this
      simpa only [refl, neg_neg, Prod.mk.eta] using this
    have add : ∀ (x y : ℝ) (p q : ℝ × ℝ), refl (x • p + y • q) = x • refl p + y • refl q := by
      intro x y p q; ext <;> simp [refl]; ring
    have sub : ∀ p q : ℝ × ℝ, refl (p - q) = refl p - refl q := by
      intro p q; ext <;> simp [refl]; ring
    have := cone_of_pentagon (d := refl d) hP hb hα hN' s1n s2n t1n t2n
      (by rw [hs, add, sub, sub]) (by rw [ht, add, sub, sub])
    refine le_of_eq_of_le ?_ this
    simp only [refl]; ring

/-- The first inequality: `d = pB - pA` lies in both cones. -/
theorem not_locallyRupert_mid {T B0 pA A0 pB : ℝ × ℝ} {b α : ℝ}
    (hP : EitherPentagon T B0 pA A0 pB) (hb : b ≠ 0) (hα : α ≠ 0)
    (hN : ¬ IsLocallyRupert (mirrorSolid T B0 A0 pB pA b α)) :
    (B0.1 - T.1) * (pB.1 - pA.1) + (B0.2 - T.2) * (pB.2 - pA.2) ≤ 0 := by
  have key : ∀ T B0 pA A0 pB : ℝ × ℝ, Pentagon T B0 pA A0 pB →
      (∃ s1 s2 : ℝ, 0 ≤ s1 ∧ 0 ≤ s2 ∧ pB - pA = s1 • (pB - T) + s2 • (pB - A0)) ∧
      (∃ t1 t2 : ℝ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ pB - pA = t1 • (B0 - pA) + t2 • (A0 - pA)) := by
    intro T B0 pA A0 pB hP
    -- Cramer's rule in a corner
    have cramer : ∀ u v w : ℝ × ℝ, 0 < det2 u v → 0 ≤ det2 w v → 0 ≤ det2 u w →
        ∃ s1 s2 : ℝ, 0 ≤ s1 ∧ 0 ≤ s2 ∧ w = s1 • u + s2 • v := by
      intro u v w huv h1 h2
      refine ⟨det2 w v / det2 u v, det2 u w / det2 u v, div_nonneg h1 huv.le,
        div_nonneg h2 huv.le, ?_⟩
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;>
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff huv.ne'] <;>
        simp only [det2] <;> ring
    have e : ∀ u v : ℝ × ℝ, ∀ p q r : ℝ × ℝ, 0 < orient p q r →
        orient p q r = det2 u v → 0 < det2 u v := fun u v p q r h h' => h' ▸ h
    constructor
    · refine cramer _ _ _ (e _ _ _ _ _ hP.h034 ?_) (le_of_lt (e _ _ _ _ _ hP.h234 ?_))
        (le_of_lt (e _ _ _ _ _ hP.h024 ?_)) <;>
        (simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring)
    · obtain ⟨t2, t1, t2n, t1n, h⟩ := cramer (A0 - pA) (B0 - pA) (pB - pA)
        (e _ _ _ _ _ hP.h123 (by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring))
        (le_of_lt (e _ _ _ _ _ hP.h124 (by
          simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring)))
        (le_of_lt (e _ _ _ _ _ hP.h234 (by
          simp only [orient, det2, Prod.fst_sub, Prod.snd_sub])))
      exact ⟨t1, t2, t1n, t2n, h.trans (add_comm _ _)⟩
  have sub : ∀ p q : ℝ × ℝ, refl (p - q) = refl p - refl q := by
    intro p q; ext <;> simp [refl]; ring
  have add : ∀ (x y : ℝ) (p q : ℝ × ℝ), refl (x • p + y • q) = x • refl p + y • refl q := by
    intro x y p q; ext <;> simp [refl]; ring
  have inv : ∀ p : ℝ × ℝ, refl (refl p) = p := by intro p; simp [refl]
  obtain ⟨⟨s1, s2, s1n, s2n, hs⟩, ⟨t1, t2, t1n, t2n, ht⟩⟩ :
      (∃ s1 s2 : ℝ, 0 ≤ s1 ∧ 0 ≤ s2 ∧ pB - pA = s1 • (pB - T) + s2 • (pB - A0)) ∧
      (∃ t1 t2 : ℝ, 0 ≤ t1 ∧ 0 ≤ t2 ∧ pB - pA = t1 • (B0 - pA) + t2 • (A0 - pA)) := by
    rcases hP with hP' | hP'
    · exact key _ _ _ _ _ hP'
    · obtain ⟨⟨s1, s2, s1n, s2n, hs⟩, ⟨t1, t2, t1n, t2n, ht⟩⟩ := key _ _ _ _ _ hP'
      refine ⟨⟨s1, s2, s1n, s2n, ?_⟩, ⟨t1, t2, t1n, t2n, ?_⟩⟩
      · have := congrArg refl hs
        simpa only [sub, add, inv] using this
      · have := congrArg refl ht
        simpa only [sub, add, inv] using this
  exact not_locallyRupert_cone hP hb hα hN s1n s2n t1n t2n hs ht

/-! ## A mirror in general position -/

/-- An isometry multiplies all face determinants by the same sign. -/
theorem det4_isometry (Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (o : ℝ³) :
    ∃ D : ℝ, (D = 1 ∨ D = -1) ∧ ∀ a b c d : ℝ³,
      det4 (Φ a + o) (Φ b + o) (Φ c + o) (Φ d + o) = D * det4 a b c d := by
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin 3) (Fin 3) ℝ, G.toEuclideanLin = Φ.toLinearEquiv.toLinearMap :=
    ⟨Matrix.toEuclideanLin.symm Φ.toLinearEquiv.toLinearMap, by simp⟩
  have hGx : ∀ x, G.toEuclideanLin x = Φ x := fun x => by rw [hG]; rfl
  have hO : G ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    have h4 := Φ.inner_map_map (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))
    rw [← hGx, ← hGx] at h4
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h4
    fin_cases i <;> fin_cases j <;>
      simpa [Fin.sum_univ_three, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h4
  have hD : G.det * G.det = 1 := by
    have := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' _ _).1 hO)
    simpa [Matrix.star_eq_conjTranspose, Matrix.det_mul, Matrix.det_transpose] using this
  refine ⟨G.det, mul_self_eq_one_iff.1 hD, fun a b c d => ?_⟩
  have app : ∀ (x : ℝ³) (i : Fin 3), Φ x i = G i 0 * x 0 + G i 1 * x 1 + G i 2 * x 2 := by
    intro x i
    rw [← hGx]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [det4, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    Matrix.det_fin_three]
  simp [app]
  ring

/-- **A type 34 solid with a mirror that is not locally Rupert.** The solid `x` is labelled
as in type 34 (possibly mirrored), and the reflection in the plane through `o` with unit normal `n`
fixes `0`, `3`, `6` and swaps `1, 2` and `4, 5`. Let `mB`, `mA` be the middles of the two swapped
pairs. Then every `d` in both of the cones `cone (mB - x 6, mB - x 3)` and
`cone (x 0 - mA, x 3 - mA)` has `⟪x 0 - x 6, d⟫ ≤ 0`, and `⟪x 0 - x 6, mB - mA⟫ ≤ 0`. -/
theorem not_locallyRupert_of_mirror {x : Fin 7 → ℝ³} {n o : ℝ³} (hx : HasType 4 x)
    (hn : ‖n‖ = 1)
    (hm : ∀ i, x ((![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) i) = x i - (2 * ⟪x i - o, n⟫) • n)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    (∀ (d : ℝ³) (s1 s2 t1 t2 : ℝ), 0 ≤ s1 → 0 ≤ s2 → 0 ≤ t1 → 0 ≤ t2 →
      d = s1 • ((1 / 2 : ℝ) • (x 1 + x 2) - x 6) + s2 • ((1 / 2 : ℝ) • (x 1 + x 2) - x 3) →
      d = t1 • (x 0 - (1 / 2 : ℝ) • (x 4 + x 5)) + t2 • (x 3 - (1 / 2 : ℝ) • (x 4 + x 5)) →
      ⟪x 0 - x 6, d⟫ ≤ 0) ∧
    ⟪x 0 - x 6, (1 / 2 : ℝ) • (x 1 + x 2) - (1 / 2 : ℝ) • (x 4 + x 5)⟫ ≤ 0 := by
  classical
  -- a frame with the mirror normal as first axis
  set e : ℝ³ := EuclideanSpace.single 0 1 with he
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³, Φ e = n :=
    ⟨(Submodule.span ℝ {e - n})ᗮ.reflection, Submodule.reflection_sub (by simp [he, hn])⟩
  set y : Fin 7 → ℝ³ := fun i => Φ.symm (x i - o) with hydef
  have hxy : ∀ i, x i = Φ (y i) + o := by intro i; simp [hydef]
  have first : ∀ i, y i 0 = ⟪x i - o, n⟫ := by
    intro i
    have h1 := Φ.inner_map_map e (y i)
    rw [hΦ] at h1
    have h2 : Φ (y i) = x i - o := by simp [hydef]
    rw [h2, real_inner_comm] at h1
    rw [h1, he, EuclideanSpace.inner_single_left]
    simp
  have hmy : ∀ i, y ((![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) i) = y i - (2 * y i 0) • e := by
    intro i
    have h1 : Φ.symm n = e := by rw [← hΦ, Φ.symm_apply_apply]
    rw [first]
    simp only [hydef]
    rw [hm i, sub_right_comm, map_sub, map_smul, h1]
  have c0 : ∀ i, (y ((![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) i)) 0 = -(y i 0) ∧
      (y ((![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) i)) 1 = y i 1 ∧
      (y ((![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) i)) 2 = y i 2 := by
    intro i
    rw [hmy]
    refine ⟨?_, ?_, ?_⟩ <;> simp [he]; ring
  have z : ∀ i, (![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) i = i → y i 0 = 0 := by
    intro i hi
    have := (c0 i).1
    rw [hi] at this
    linarith
  set T : ℝ × ℝ := (y 6 1, y 6 2) with hT
  set B0 : ℝ × ℝ := (y 0 1, y 0 2) with hB0
  set A0 : ℝ × ℝ := (y 3 1, y 3 2) with hA0
  set pB : ℝ × ℝ := (y 1 1, y 1 2) with hpB
  set pA : ℝ × ℝ := (y 4 1, y 4 2) with hpA
  set b := y 1 0 with hb
  set α := y 4 0 with hα
  have mk : ∀ (v : ℝ³) (s : ℝ) (p : ℝ × ℝ), v 0 = s → v 1 = p.1 → v 2 = p.2 → v = pt s p := by
    intro v s p h0 h1 h2
    ext i
    fin_cases i <;> simpa [pt]
  have hy : y = mirrorLabel T B0 A0 pB pA b α := by
    funext i
    fin_cases i
    · exact mk _ _ _ (z 0 rfl) rfl rfl
    · exact mk _ _ _ rfl rfl rfl
    · exact mk _ _ _ (c0 1).1 (c0 1).2.1 (c0 1).2.2
    · exact mk _ _ _ (z 3 rfl) rfl rfl
    · exact mk _ _ _ rfl rfl rfl
    · exact mk _ _ _ (c0 4).1 (c0 4).2.1 (c0 4).2.2
    · exact mk _ _ _ (z 6 rfl) rfl rfl
  -- the faces in the frame
  obtain ⟨D, hD, hdet⟩ := det4_isometry Φ o
  have neg : ∀ a b c d : ℝ³, det4 (-a) (-b) (-c) (-d) = -det4 a b c d := by
    intro a b c d
    simp only [det4, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    simp
    ring
  have hy' : OrientedFaces 4 y ∨ OrientedFaces 4 (fun i => -y i) := by
    have pos : ∀ f ∈ faces 4, ∀ l, det4 (x f.1) (x f.2.1) (x f.2.2) (x l) =
        D * det4 (y f.1) (y f.2.1) (y f.2.2) (y l) := by
      intro f _ l; rw [hxy f.1, hxy f.2.1, hxy f.2.2, hxy l, hdet]
    rcases hx with hx | hx <;> rcases hD with hD | hD
    · refine Or.inl fun f hf l h1 h2 h3 => ?_
      have := hx f hf l h1 h2 h3
      rwa [pos f hf, hD, one_mul] at this
    · refine Or.inr fun f hf l h1 h2 h3 => ?_
      have := hx f hf l h1 h2 h3
      rw [pos f hf, hD, neg_one_mul] at this
      rwa [neg]
    · refine Or.inr fun f hf l h1 h2 h3 => ?_
      have := hx f hf l h1 h2 h3
      rw [neg, pos f hf, hD, one_mul] at this
      rwa [neg]
    · refine Or.inl fun f hf l h1 h2 h3 => ?_
      have := hx f hf l h1 h2 h3
      rwa [neg, pos f hf, hD, neg_one_mul, neg_neg] at this
  have key : α * b < 0 ∧ EitherPentagon T B0 pA A0 pB := by
    rcases hy' with h | h
    · rw [hy] at h
      obtain ⟨h1, h2⟩ := pentagon_of_type34 h
      exact ⟨h1, h2.imp And.right And.right⟩
    · have e' : (fun i => -y i) = mirrorLabel (-T) (-B0) (-A0) (-pB) (-pA) (-b) (-α) := by
        have npt : ∀ (s : ℝ) (p : ℝ × ℝ), -pt s p = pt (-s) (-p) := by
          intro s p; ext i; fin_cases i <;> simp [pt]
        rw [hy]; funext i
        fin_cases i <;> simp [mirrorLabel, npt]
      rw [e'] at h
      obtain ⟨h1, h2⟩ := pentagon_of_type34 h
      have o' : ∀ a b c : ℝ × ℝ, orient (-a) (-b) (-c) = orient a b c := by
        intro a b c; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
          Prod.snd_neg]; ring
      have rn : ∀ p : ℝ × ℝ, refl (-p) = -refl p := by intro p; simp [refl]
      have P : ∀ a b c d e : ℝ × ℝ, Pentagon (-a) (-b) (-c) (-d) (-e) → Pentagon a b c d e := by
        intro a b c d e h
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := h
        rw [o'] at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
        exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
      refine ⟨by rwa [neg_mul_neg] at h1, h2.imp (fun h => P _ _ _ _ _ h.2) (fun h => P _ _ _ _ _ ?_)⟩
      simpa only [rn] using h.2
  obtain ⟨hαb, hP⟩ := key
  have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hαb; exact lt_irrefl _ hαb
  have hα0 : α ≠ 0 := fun h => by rw [h, zero_mul] at hαb; exact lt_irrefl _ hαb
  have hN' : ¬ IsLocallyRupert (mirrorSolid T B0 A0 pB pA b α) := by
    intro h
    refine hN ?_
    have := isLocallyRupert_image_isometry Φ (r := 1) one_ne_zero o h
    rw [← image_mirrorLabel, ← hy, Finset.image_image] at this
    have e' : ((fun v => o + (1 : ℝ) • Φ v) ∘ y) = x := by
      funext i; simp [hxy i, add_comm]
    rwa [e'] at this
  -- differences and inner products in the frame
  have mB : (1 / 2 : ℝ) • (x 1 + x 2) = Φ (pt 0 pB) + o := by
    have : pt 0 pB = (1 / 2 : ℝ) • (y 1 + y 2) := by
      rw [hy]; ext i; fin_cases i <;> simp [mirrorLabel, pt] <;> ring
    rw [this, hxy 1, hxy 2, map_smul, map_add]; module
  have mA : (1 / 2 : ℝ) • (x 4 + x 5) = Φ (pt 0 pA) + o := by
    have : pt 0 pA = (1 / 2 : ℝ) • (y 4 + y 5) := by
      rw [hy]; ext i; fin_cases i <;> simp [mirrorLabel, pt] <;> ring
    rw [this, hxy 4, hxy 5, map_smul, map_add]; module
  have x6 : x 6 = Φ (pt 0 T) + o := by rw [hxy 6, hy]; rfl
  have x0 : x 0 = Φ (pt 0 B0) + o := by rw [hxy 0, hy]; rfl
  have x3 : x 3 = Φ (pt 0 A0) + o := by rw [hxy 3, hy]; rfl
  have df : ∀ u v : ℝ³, Φ u + o - (Φ v + o) = Φ (u - v) := by
    intro u v; rw [map_sub]; abel
  have pd : ∀ p q : ℝ × ℝ, pt 0 p - pt 0 q = pt 0 (p - q) := by
    intro p q; ext i; fin_cases i <;> simp [pt]
  have pc : ∀ (s t : ℝ) (p q : ℝ × ℝ), s • pt 0 p + t • pt 0 q = pt 0 (s • p + t • q) := by
    intro s t p q; ext i; fin_cases i <;> simp [pt]
  have ip : ∀ d : ℝ × ℝ, ⟪x 0 - x 6, Φ (pt 0 d)⟫ =
      (B0.1 - T.1) * d.1 + (B0.2 - T.2) * d.2 := by
    intro d
    rw [x0, x6, df, Φ.inner_map_map, pd]
    simp only [pt, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Prod.fst_sub, Prod.snd_sub]
    ring
  constructor
  · intro d s1 s2 t1 t2 s1n s2n t1n t2n hs ht
    rw [mB, x6, x3, df, df, pd, pd, ← map_smul, ← map_smul, ← map_add, pc] at hs
    rw [mA, x0, x3, df, df, pd, pd, ← map_smul, ← map_smul, ← map_add, pc] at ht
    have heq := Φ.injective (hs.symm.trans ht)
    have heq' : s1 • (pB - T) + s2 • (pB - A0) = t1 • (B0 - pA) + t2 • (A0 - pA) := by
      have h1 := congrArg (fun v : ℝ³ => v 1) heq
      have h2 := congrArg (fun v : ℝ³ => v 2) heq
      simp only [pt, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.tail_cons, Matrix.head_cons] at h1 h2
      exact Prod.ext h1 h2
    rw [hs, ip]
    exact not_locallyRupert_cone hP hb0 hα0 hN' s1n s2n t1n t2n rfl heq'
  · rw [mB, mA, df, pd, ip]
    exact not_locallyRupert_mid hP hb0 hα0 hN'

/-- The hypotheses of `pentagon_of_type34` are satisfiable: a type 34 solid with a mirror. -/
example : OrientedFaces 4 (mirrorLabel (0, 10) (-10, 0) (6, -6) (4, 4) (-4, -4) 6 (-4)) := by
  intro f hf l h1 h2 h3
  fin_cases hf <;> fin_cases l <;> (try exact absurd rfl h1) <;> (try exact absurd rfl h2) <;>
    (try exact absurd rfl h3) <;> simp [mirrorLabel, det4_pt, orient, det2] <;> norm_num

end MinimalityExtra.SliceMirror
