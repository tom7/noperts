module

public import MinimalityExtra.MirrorThree
public import Mathlib.Analysis.Convex.Independent
public import MinimalityExtra
import MinimalityExtra.SymmetryLimit

/-!
# Solids with a mirror and three vertices in it

A solid with 7 vertices, three of them in a mirror plane, is locally Rupert if one of the two mirror
pairs is joined by a segment through the interior.
-/

@[expose] public section

namespace MinimalityExtra.MirrorThree

open scoped RealInnerProductSpace
open Finset Minimality

/-- The solid in coordinates, with the mirror as the plane where the first coordinate is `0`. The
last two facts say that no vertex is a convex combination of four others, and that the image of the
pair `x 5, x 6` is strictly inside the shadow. -/
structure Frame (x : Fin 7 → ℝ³) : Prop where
  h0 : x 0 0 = 0
  h1 : x 1 0 = 0
  h2 : x 2 0 = 0
  h4 : x 4 = P (-(x 3 0)) (x 3 1) (x 3 2)
  h6 : x 6 = P (-(x 5 0)) (x 5 1) (x 5 2)
  ext : ∀ i j k l m : Fin 7, j ≠ i → k ≠ i → l ≠ i → m ≠ i → ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b →
    0 ≤ c → 0 ≤ d → a + b + c + d = 1 → x i ≠ a • x j + b • x k + c • x l + d • x m
  ins : ∀ α β m : ℝ, (α ≠ 0 ∨ β ≠ 0) → (∀ i, m ≤ α * x i 1 + β * x i 2) →
    m < α * x 5 1 + β * x 5 2

variable {x : Fin 7 → ℝ³}

theorem eq_P (y : ℝ³) : y = P (y 0) (y 1) (y 2) := by
  ext i; fin_cases i <;> rfl

theorem ne_zero_of_ar {ε a1 a2 b1 b2 c1 c2 : ℝ} (h : 0 < ε * ar a1 a2 b1 b2 c1 c2) :
    -(b2 - a2) ≠ 0 ∨ (b1 - a1) ≠ 0 := by
  by_contra hc
  push Not at hc
  have : b2 - a2 = 0 := by linarith [hc.1]
  simp [ar, hc.2, this] at h

theorem Frame.inside (F : Frame x) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {i j : Fin 7}
    (hne : -(x j 2 - x i 2) ≠ 0 ∨ x j 1 - x i 1 ≠ 0)
    (h : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 → 0 ≤ ε * ar (x i 1) (x i 2) (x j 1) (x j 2) (x k 1) (x k 2)) :
    0 < ε * ar (x i 1) (x i 2) (x j 1) (x j 2) (x 5 1) (x 5 2) := by
  simp only [ar] at *
  by_contra hn
  push Not at hn
  have e4 : x 4 1 = x 3 1 ∧ x 4 2 = x 3 2 := by rw [F.h4]; simp
  have e6 : x 6 1 = x 5 1 ∧ x 6 2 = x 5 2 := by rw [F.h6]; simp
  have := F.ins (ε * -(x j 2 - x i 2)) (ε * (x j 1 - x i 1))
    (ε * -(x j 2 - x i 2) * x 5 1 + ε * (x j 1 - x i 1) * x 5 2) ?_ ?_
  · exact lt_irrefl _ this
  · have : ε ≠ 0 := by rcases hε with e | e <;> simp [e]
    exact hne.imp (mul_ne_zero this) (mul_ne_zero this)
  · intro k
    fin_cases k
    · have := h 0 (by simp); simp only [Fin.zero_eta]; linarith
    · have := h 1 (by simp); simp only [Fin.mk_one]; linarith
    · have := h 2 (by simp); simp only [Fin.reduceFinMk]; linarith
    · have := h 3 (by simp); simp only [Fin.reduceFinMk]; linarith
    · have := h 3 (by simp); simp only [Fin.reduceFinMk]; rw [e4.1, e4.2]; linarith
    · simp only [Fin.reduceFinMk]; linarith
    · simp only [Fin.reduceFinMk]; rw [e6.1, e6.2]

/-- `q` is not beyond both sides at the corner `i`. -/
theorem Frame.corner (F : Frame x) {ε : ℝ} {i j k : Fin 7} (hi : x i 0 = 0) (hj : x j 0 = 0)
    (hk : x k 0 = 0) (hij : j ≠ i) (hik : k ≠ i) (h3 : 3 ≠ i) (h4 : 4 ≠ i)
    (hT : 0 < ε * ar (x i 1) (x i 2) (x j 1) (x j 2) (x k 1) (x k 2))
    (h1 : ε * ar (x i 1) (x i 2) (x j 1) (x j 2) (x 3 1) (x 3 2) ≤ 0)
    (h2 : ε * ar (x k 1) (x k 2) (x i 1) (x i 2) (x 3 1) (x 3 2) ≤ 0) : False := by
  simp only [ar] at *
  set T := ε * ((x j 1 - x i 1) * (x k 2 - x i 2) - (x j 2 - x i 2) * (x k 1 - x i 1)) with hTd
  set s := ε * ((x j 1 - x i 1) * (x 3 2 - x i 2) - (x j 2 - x i 2) * (x 3 1 - x i 1)) with hs
  set t := ε * ((x i 1 - x k 1) * (x 3 2 - x k 2) - (x i 2 - x k 2) * (x 3 1 - x k 1)) with ht
  have hS : 0 < T - s - t := by linarith
  refine F.ext i j k 3 4 hij hik h3 h4 (-t / (T - s - t)) (-s / (T - s - t)) (T / 2 / (T - s - t))
    (T / 2 / (T - s - t)) (div_nonneg (by linarith) hS.le) (div_nonneg (by linarith) hS.le)
    (div_nonneg (by linarith) hS.le) (div_nonneg (by linarith) hS.le) (by field_simp; ring) ?_
  rw [F.h4]
  ext l
  fin_cases l
  · simp [hi, hj, hk]
  · simp
    field_simp
    simp only [hTd, hs, ht]; ring
  · simp
    field_simp
    simp only [hTd, hs, ht]; ring

/-- Three vertices in the mirror plane are not collinear. -/
theorem Frame.ar_ne (F : Frame x) : ar (x 0 1) (x 0 2) (x 1 1) (x 1 2) (x 2 1) (x 2 2) ≠ 0 := by
  intro h
  simp only [ar] at h
  have hd : 0 < (x 1 1 - x 0 1) ^ 2 + (x 1 2 - x 0 2) ^ 2 := by
    by_contra hn
    push Not at hn
    have e1 : x 1 1 = x 0 1 := by nlinarith only [hn, sq_nonneg (x 1 2 - x 0 2)]
    have e2 : x 1 2 = x 0 2 := by nlinarith only [hn, sq_nonneg (x 1 1 - x 0 1)]
    refine F.ext 1 0 0 0 0 (by decide) (by decide) (by decide) (by decide) 1 0 0 0 (by simp)
      (by simp) (by simp) (by simp) (by simp) ?_
    ext l; fin_cases l <;> simp [F.h0, F.h1, e1, e2]
  set D := (x 1 1 - x 0 1) ^ 2 + (x 1 2 - x 0 2) ^ 2 with hD
  set t := ((x 2 1 - x 0 1) * (x 1 1 - x 0 1) + (x 2 2 - x 0 2) * (x 1 2 - x 0 2)) / D with ht
  have t1 : x 2 1 = x 0 1 + t * (x 1 1 - x 0 1) := by
    rw [ht]; field_simp; rw [hD]; linear_combination (-(x 1 2 - x 0 2)) * h
  have t2 : x 2 2 = x 0 2 + t * (x 1 2 - x 0 2) := by
    rw [ht]; field_simp; rw [hD]; linear_combination (x 1 1 - x 0 1) * h
  rcases lt_or_ge t 0 with c | c
  · have hS : 0 < 1 - t := by linarith
    refine F.ext 0 2 1 1 1 (by decide) (by decide) (by decide) (by decide) (1 / (1 - t))
      (-t / (1 - t)) 0 0 (by positivity) (div_nonneg (by linarith) hS.le) le_rfl le_rfl
      (by field_simp; ring) ?_
    ext l
    fin_cases l
    · simp [F.h0, F.h1, F.h2]
    · simp [t1]; field_simp; ring
    · simp [t2]; field_simp; ring
  rcases le_or_gt t 1 with c' | c'
  · refine F.ext 2 1 0 0 0 (by decide) (by decide) (by decide) (by decide) t (1 - t) 0 0 c
      (by linarith) le_rfl le_rfl (by ring) ?_
    ext l
    fin_cases l
    · simp [F.h0, F.h1, F.h2]
    · simp [t1]; ring
    · simp [t2]; ring
  · have hS : 0 < t := by linarith
    refine F.ext 1 2 0 0 0 (by decide) (by decide) (by decide) (by decide) (1 / t)
      ((t - 1) / t) 0 0 (by positivity) (div_nonneg (by linarith) hS.le) le_rfl le_rfl
      (by field_simp; ring) ?_
    ext l
    fin_cases l
    · simp [F.h0, F.h1, F.h2]
    · simp [t1]; field_simp; ring
    · simp [t2]; field_simp; ring

/-- One of the points over `q` and one of the points over `p`, both on the positive side. -/
theorem Frame.pairs (F : Frame x) : ∃ X Y : ℝ, 0 < X ∧ 0 < Y ∧
    ((x 3 = P X (x 3 1) (x 3 2) ∧ x 4 = P (-X) (x 3 1) (x 3 2)) ∨
      (x 3 = P (-X) (x 3 1) (x 3 2) ∧ x 4 = P X (x 3 1) (x 3 2))) ∧
    ((x 5 = P Y (x 5 1) (x 5 2) ∧ x 6 = P (-Y) (x 5 1) (x 5 2)) ∨
      (x 5 = P (-Y) (x 5 1) (x 5 2) ∧ x 6 = P Y (x 5 1) (x 5 2))) := by
  have n3 : x 3 0 ≠ 0 := by
    intro h
    refine F.ext 3 4 4 4 4 (by decide) (by decide) (by decide) (by decide) 1 0 0 0 (by simp)
      (by simp) (by simp) (by simp) (by simp) ?_
    rw [F.h4]; ext l; fin_cases l <;> simp [h]
  have n5 : x 5 0 ≠ 0 := by
    intro h
    refine F.ext 5 6 6 6 6 (by decide) (by decide) (by decide) (by decide) 1 0 0 0 (by simp)
      (by simp) (by simp) (by simp) (by simp) ?_
    rw [F.h6]; ext l; fin_cases l <;> simp [h]
  refine ⟨|x 3 0|, |x 5 0|, abs_pos.2 n3, abs_pos.2 n5, ?_, ?_⟩
  · rcases lt_or_gt_of_ne n3 with h | h
    · right; rw [abs_of_neg h, neg_neg]; exact ⟨eq_P _, F.h4⟩
    · left; rw [abs_of_pos h]; exact ⟨eq_P _, F.h4⟩
  · rcases lt_or_gt_of_ne n5 with h | h
    · right; rw [abs_of_neg h, neg_neg]; exact ⟨eq_P _, F.h6⟩
    · left; rw [abs_of_pos h]; exact ⟨eq_P _, F.h6⟩

theorem Frame.hasInwardMotion_of_beyond (F : Frame x) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {i j k : Fin 7}
    (hi : x i 0 = 0) (hj : x j 0 = 0) (hk : x k 0 = 0)
    (hj' : j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 6)
    (hc : ∀ l : Fin 7, l = i ∨ l = j ∨ l = k ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6)
    (hc' : ∀ l : Fin 7, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 → l = i ∨ l = j ∨ l = k ∨ l = 3)
    (hT : 0 < ε * ar (x i 1) (x i 2) (x j 1) (x j 2) (x k 1) (x k 2))
    (h1 : 0 < ε * ar (x i 1) (x i 2) (x j 1) (x j 2) (x 3 1) (x 3 2))
    (h2 : 0 < ε * ar (x j 1) (x j 2) (x k 1) (x k 2) (x 3 1) (x 3 2))
    (h3 : ε * ar (x k 1) (x k 2) (x i 1) (x i 2) (x 3 1) (x 3 2) ≤ 0) :
    Minimality.HasInwardMotion (univ.image x) := by
  obtain ⟨X, Y, hX, hY, hq, hp⟩ := F.pairs
  have mem : ∀ l, x l ∈ univ.image x := fun l => mem_image_of_mem _ (mem_univ l)
  have hP : ∀ {l : Fin 7}, x l 0 = 0 → x l = P 0 (x l 1) (x l 2) := fun {l} h => by
    conv_lhs => rw [eq_P (x l), h]
  have hqi : 0 < ε * ar (x 3 1) (x 3 2) (x i 1) (x i 2) (x j 1) (x j 2) := by
    simp only [ar] at *; linarith
  have hkq : 0 < ε * ar (x k 1) (x k 2) (x 3 1) (x 3 2) (x j 1) (x j 2) := by
    simp only [ar] at *; linarith
  have hkqi : 0 ≤ ε * ar (x k 1) (x k 2) (x 3 1) (x 3 2) (x i 1) (x i 2) := by
    simp only [ar] at *; linarith
  refine Conf.hasInwardMotion (ε := ε) (a1 := x i 1) (a2 := x i 2) (b1 := x j 1) (b2 := x j 2)
    (c1 := x k 1) (c2 := x k 2) (q1 := x 3 1) (q2 := x 3 2) (p1 := x 5 1) (p2 := x 5 2)
    (X := X) (Y := Y)
    { hε := hε, hX := hX, hY := hY
      ma := hP hi ▸ mem i, mb := hP hj ▸ mem j, mc := hP hk ▸ mem k
      mq := ?_, mq' := ?_, mp := ?_, mp' := ?_, cover := ?_
      abc := hT, cqa := hkqi, qab := hqi, bcq := h2
      qap := ?_, abp := ?_, bcp := ?_, cqp := ?_, hz := ?_ }
  · rcases hq with h | h
    exacts [h.1 ▸ mem 3, h.2 ▸ mem 4]
  · rcases hq with h | h
    exacts [h.2 ▸ mem 4, h.1 ▸ mem 3]
  · rcases hp with h | h
    exacts [h.1 ▸ mem 5, h.2 ▸ mem 6]
  · rcases hp with h | h
    exacts [h.2 ▸ mem 6, h.1 ▸ mem 5]
  · intro y hy
    obtain ⟨l, -, rfl⟩ := mem_image.1 hy
    rcases hc l with h | h | h | h | h | h | h
    · exact Or.inl (by rw [h]; exact hP hi)
    · exact Or.inr (Or.inl (by rw [h]; exact hP hj))
    · exact Or.inr (Or.inr (Or.inl (by rw [h]; exact hP hk)))
    · subst h; rcases hq with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h.1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1))))
    · subst h; rcases hq with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.2))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h.2)))
    · subst h; rcases hp with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.1)))))
    · subst h; rcases hp with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.2)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.2)))))
  · refine F.inside hε (ne_zero_of_ar hqi) fun l hl => ?_
    rcases hc' l hl with h | h | h | h <;> subst h <;> simp only [ar] at * <;> linarith
  · refine F.inside hε (ne_zero_of_ar hT) fun l hl => ?_
    rcases hc' l hl with h | h | h | h <;> subst h <;> simp only [ar] at * <;> linarith
  · refine F.inside hε (ne_zero_of_ar h2) fun l hl => ?_
    rcases hc' l hl with h | h | h | h <;> subst h <;> simp only [ar] at * <;> linarith
  · refine F.inside hε (ne_zero_of_ar hkq) fun l hl => ?_
    rcases hc' l hl with h | h | h | h <;> subst h <;> simp only [ar] at * <;> linarith
  · rintro ⟨e1, e2⟩
    obtain ⟨iq, hiq, eq⟩ : ∃ iq : Fin 7, (iq = 3 ∨ iq = 4) ∧ x iq = P X (x 3 1) (x 3 2) := by
      rcases hq with h | h
      exacts [⟨3, by simp, h.1⟩, ⟨4, by simp, h.2⟩]
    obtain ⟨ip, hip, ep⟩ : ∃ ip : Fin 7, (ip = 5 ∨ ip = 6) ∧ x ip = P Y (x 5 1) (x 5 2) := by
      rcases hp with h | h
      exacts [⟨5, by simp, h.1⟩, ⟨6, by simp, h.2⟩]
    have n1 : iq ≠ ip := by rcases hiq with h | h <;> rcases hip with h' | h' <;> subst h h' <;> decide
    have n2 : j ≠ iq := by rcases hiq with h | h <;> subst h <;> (clear * - hε hj' hq hp hip; tauto)
    have n3 : j ≠ ip := by rcases hip with h | h <;> subst h <;> (clear * - hε hj' hq hp hiq; tauto)
    rcases le_total Y X with c | c
    · refine F.ext ip j iq iq iq n3 n1 n1 n1 (1 - Y / X) (Y / X) 0 0
        (by rw [sub_nonneg]; exact div_le_one_of_le₀ c hX.le) (by positivity) le_rfl le_rfl
        (by ring) ?_
      rw [ep, eq, hP hj]
      ext l
      fin_cases l
      · simp; field_simp
      · simp; field_simp; linear_combination -e1
      · simp; field_simp; linear_combination -e2
    · refine F.ext iq j ip ip ip n2 n1.symm n1.symm n1.symm (1 - X / Y) (X / Y) 0 0
        (by rw [sub_nonneg]; exact div_le_one_of_le₀ c hY.le) (by positivity) le_rfl le_rfl
        (by ring) ?_
      rw [ep, eq, hP hj]
      ext l
      fin_cases l
      · simp; field_simp
      · simp; field_simp; linear_combination e1
      · simp; field_simp; linear_combination e2

/-- If the shadow on the mirror is the triangle of the three vertices in it, look along the normal. -/
theorem Frame.hasInwardMotion_of_triangle (F : Frame x) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h1 : 0 < ε * ar (x 0 1) (x 0 2) (x 1 1) (x 1 2) (x 3 1) (x 3 2))
    (h2 : 0 < ε * ar (x 1 1) (x 1 2) (x 2 1) (x 2 2) (x 3 1) (x 3 2))
    (h3 : 0 < ε * ar (x 2 1) (x 2 2) (x 0 1) (x 0 2) (x 3 1) (x 3 2)) :
    Minimality.HasInwardMotion (univ.image x) := by
  have mem : ∀ l, x l ∈ univ.image x := fun l => mem_image_of_mem _ (mem_univ l)
  have p1 : 0 < ε * ar (x 0 1) (x 0 2) (x 1 1) (x 1 2) (x 5 1) (x 5 2) := by
    refine F.inside hε (ne_zero_of_ar h1) fun l hl => ?_
    rcases hl with h | h | h | h <;> subst h <;> simp only [ar] at * <;> linarith
  have p2 : 0 < ε * ar (x 1 1) (x 1 2) (x 2 1) (x 2 2) (x 5 1) (x 5 2) := by
    refine F.inside hε (ne_zero_of_ar h2) fun l hl => ?_
    rcases hl with h | h | h | h <;> subst h <;> simp only [ar] at * <;> linarith
  have p3 : 0 < ε * ar (x 2 1) (x 2 2) (x 0 1) (x 0 2) (x 5 1) (x 5 2) := by
    refine F.inside hε (ne_zero_of_ar h3) fun l hl => ?_
    rcases hl with h | h | h | h <;> subst h <;> simp only [ar] at * <;> linarith
  have hu : P ε 0 0 ≠ 0 := fun h => by
    have := congrArg (fun z : ℝ³ => z 0) h
    rcases hε with h | h <;> simp [h] at this
  simp only [ar] at *
  have left : ∀ {a b m : ℝ³} (v w : ℝ³), 0 < ε * ((b 1 - a 1) * (m 2 - a 2) - (b 2 - a 2) * (m 1 - a 1)) →
      Left (P ε 0 0) v w a b m := by
    intro a b m v w h
    left
    rw [eq_P a, eq_P b, eq_P m, det3_P]
    linarith
  have up : ∀ {a b : ℝ³} (v1 v2 w1 w2 : ℝ), a 0 = 0 → b 0 = 0 →
      (0 < (b 1 - a 1) * v1 + (b 2 - a 2) * v2 ∨ ((b 1 - a 1) * v1 + (b 2 - a 2) * v2 = 0 ∧
        0 < (b 1 - a 1) * w1 + (b 2 - a 2) * w2)) → Up (P ε 0 0) (P 0 v1 v2) (P 0 w1 w2) a b := by
    intro a b v1 v2 w1 w2 ha hb h
    right
    rw [eq_P a, eq_P b, inner_P, inner_P, inner_P, ha, hb]
    refine ⟨by ring, h.imp (fun h => by linarith) fun h => ⟨by linarith, by linarith⟩⟩
  have hd : 0 < (x 0 1 - x 1 1) * (x 0 1 - x 1 1) + (x 0 2 - x 1 2) * (x 0 2 - x 1 2) := by
    rcases (ne_zero_of_ar (ε := ε) (c1 := x 3 1) (c2 := x 3 2) h1) with h | h
    · linarith only [mul_self_pos.2 h, mul_self_nonneg (x 1 1 - x 0 1)]
    · linarith only [mul_self_pos.2 h, mul_self_nonneg (x 1 2 - x 0 2)]
  have hd2 : 0 < (x 2 1 - x 0 1) * (x 2 1 - x 0 1) + (x 2 2 - x 0 2) * (x 2 2 - x 0 2) := by
    rcases (ne_zero_of_ar (ε := ε) (c1 := x 3 1) (c2 := x 3 2) h3) with h | h
    · linarith only [mul_self_pos.2 h, mul_self_nonneg (x 2 1 - x 0 1)]
    · linarith only [mul_self_pos.2 h, mul_self_nonneg (x 2 2 - x 0 2)]
  have rest : ∀ v w : ℝ³, ∀ y ∈ univ.image x, y ≠ x 0 → y ≠ x 1 → y ≠ x 2 →
      Left (P ε 0 0) v w (x 0) (x 1) y ∧ Left (P ε 0 0) v w (x 1) (x 2) y ∧
        Left (P ε 0 0) v w (x 2) (x 0) y := by
    intro v w y hy n0 n1 n2
    have e4 : x 4 1 = x 3 1 ∧ x 4 2 = x 3 2 := by rw [F.h4]; simp
    have e6 : x 6 1 = x 5 1 ∧ x 6 2 = x 5 2 := by rw [F.h6]; simp
    obtain ⟨l, -, rfl⟩ := mem_image.1 hy
    fin_cases l
    · exact absurd rfl n0
    · exact absurd rfl n1
    · exact absurd rfl n2
    · exact ⟨left _ _ h1, left _ _ h2, left _ _ h3⟩
    · refine ⟨left _ _ ?_, left _ _ ?_, left _ _ ?_⟩ <;> simp only [Fin.reduceFinMk, e4.1, e4.2] <;>
        assumption
    · exact ⟨left _ _ p1, left _ _ p2, left _ _ p3⟩
    · refine ⟨left _ _ ?_, left _ _ ?_, left _ _ ?_⟩ <;> simp only [Fin.reduceFinMk, e6.1, e6.2] <;>
        assumption
  rcases lt_or_ge ((x 2 1 - x 0 1) * (x 0 1 - x 1 1) + (x 2 2 - x 0 2) * (x 0 2 - x 1 2)) 0 with c | c
  · -- `x 0` is the highest corner
    refine hasInwardMotion_tri (u := P ε 0 0) (v := P 0 (x 0 1 - x 1 1) (x 0 2 - x 1 2))
      (w := P 0 (x 2 1 - x 0 1) (x 2 2 - x 0 2))
      hu (mem 0) (mem 1) (mem 2) ⟨left _ _ ?_, left _ _ ?_, left _ _ ?_⟩ (rest _ _)
      (up _ _ _ _ F.h1 F.h0 (Or.inl hd)) (Or.inl (up _ _ _ _ F.h2 F.h0 (Or.inl ?_)))
    all_goals linarith
  · -- `x 2` is the highest corner
    refine hasInwardMotion_tri (u := P ε 0 0) (v := P 0 (x 0 1 - x 1 1) (x 0 2 - x 1 2))
      (w := P 0 (x 2 1 - x 0 1) (x 2 2 - x 0 2))
      hu (mem 2) (mem 0) (mem 1) ⟨left _ _ ?_, left _ _ ?_, left _ _ ?_⟩ ?_
      (up _ _ _ _ F.h0 F.h2 ?_) (Or.inr (up _ _ _ _ F.h1 F.h0 (Or.inl hd)))
    iterate 3 linarith only [h1, h2, h3]
    · intro y hy n2 n0 n1
      obtain ⟨r1, r2, r3⟩ := rest _ _ y hy n0 n1 n2
      exact ⟨r3, r1, r2⟩
    · rcases c.lt_or_eq with c | c
      · exact Or.inl c
      · exact Or.inr ⟨c.symm, hd2⟩

theorem Frame.hasInwardMotion (F : Frame x) : Minimality.HasInwardMotion (univ.image x) := by
  obtain ⟨ε, hε, hT⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      0 < ε * ar (x 0 1) (x 0 2) (x 1 1) (x 1 2) (x 2 1) (x 2 2) := by
    rcases lt_or_gt_of_ne F.ar_ne with h | h
    exacts [⟨-1, by simp, by linarith⟩, ⟨1, by simp, by linarith⟩]
  have hT1 : 0 < ε * ar (x 1 1) (x 1 2) (x 2 1) (x 2 2) (x 0 1) (x 0 2) := by
    simp only [ar] at *; linarith
  have hT2 : 0 < ε * ar (x 2 1) (x 2 2) (x 0 1) (x 0 2) (x 1 1) (x 1 2) := by
    simp only [ar] at *; linarith
  have c0 := F.corner (i := 0) (j := 1) (k := 2) F.h0 F.h1 F.h2 (by decide) (by decide) (by decide)
    (by decide) hT
  have c1 := F.corner (i := 1) (j := 2) (k := 0) F.h1 F.h2 F.h0 (by decide) (by decide) (by decide)
    (by decide) hT1
  have c2 := F.corner (i := 2) (j := 0) (k := 1) F.h2 F.h0 F.h1 (by decide) (by decide) (by decide)
    (by decide) hT2
  rcases le_or_gt (ε * ar (x 0 1) (x 0 2) (x 1 1) (x 1 2) (x 3 1) (x 3 2)) 0 with s1 | s1
  · exact F.hasInwardMotion_of_beyond hε (i := 1) (j := 2) (k := 0) F.h1 F.h2 F.h0 (by decide)
      (by decide) (by decide) hT1 (lt_of_not_ge fun h => c1 h s1) (lt_of_not_ge fun h => c0 s1 h) s1
  rcases le_or_gt (ε * ar (x 1 1) (x 1 2) (x 2 1) (x 2 2) (x 3 1) (x 3 2)) 0 with s2 | s2
  · exact F.hasInwardMotion_of_beyond hε (i := 2) (j := 0) (k := 1) F.h2 F.h0 F.h1 (by decide)
      (by decide) (by decide) hT2 (lt_of_not_ge fun h => c2 h s2) s1 s2
  rcases le_or_gt (ε * ar (x 2 1) (x 2 2) (x 0 1) (x 0 2) (x 3 1) (x 3 2)) 0 with s3 | s3
  · exact F.hasInwardMotion_of_beyond hε (i := 0) (j := 1) (k := 2) F.h0 F.h1 F.h2 (by decide)
      (by decide) (by decide) hT s1 s2 s3
  · exact F.hasInwardMotion_of_triangle hε s1 s2 s3

/-- Three vertices of a solid with 7 vertices lie in the plane `⟪n, ·⟫ = h`, and the reflection in
this plane swaps the other four in pairs. If one of the pairs is joined by a segment through the
interior, the solid has a first-order passage. -/
theorem hasInwardMotion_of_mirror (hx : ConvexIndependent ℝ x) {n : ℝ³} {h : ℝ} (hn : ‖n‖ = 1)
    (h0 : ⟪n, x 0⟫ = h) (h1 : ⟪n, x 1⟫ = h) (h2 : ⟪n, x 2⟫ = h)
    (h4 : x 4 = x 3 - (2 * (⟪n, x 3⟫ - h)) • n) (h6 : x 6 = x 5 - (2 * (⟪n, x 5⟫ - h)) • n)
    (hm : midpoint ℝ (x 5) (x 6) ∈ interior (convexHull ℝ (Set.range x))) :
    Minimality.HasInwardMotion (univ.image x) := by
  -- a rotation that takes `n` to the first axis
  obtain ⟨S, hS, hSn⟩ : ∃ S ∈ SO3, S.toEuclideanLin n = P 1 0 0 := by
    obtain ⟨R, hR, l, hl, hRn⟩ := exists_rotation_to_ez_pos n (by rintro rfl; simp at hn)
    have hl1 : l = 1 := by
      have := inner_toEuclideanLin_SO3 hR n n
      rw [hRn, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn, norm_smul,
        Real.norm_eq_abs, abs_of_pos hl] at this
      have e : ‖ez‖ = 1 := by simp [ez]
      rw [e] at this
      nlinarith only [hl, this]
    refine ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0] * R, mul_mem ?_ hR, ?_⟩
    · rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
      constructor
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three]
      · simp [Matrix.det_fin_three]
    · have : (!![0, 0, 1; 1, 0, 0; 0, 1, 0] * R).toEuclideanLin n =
          (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin
            (R.toEuclideanLin n) := by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [this, hRn, hl1]
      ext i; fin_cases i <;> simp [ez, Matrix.toLpLin_apply]
  set c : ℝ³ := P (-h) 0 0 with hc
  set y : Fin 7 → ℝ³ := fun i => c + S.toEuclideanLin (x i) with hy
  have hin : ∀ z : ℝ³, (S.toEuclideanLin z) 0 = ⟪n, z⟫ := by
    intro z
    rw [← inner_toEuclideanLin_SO3 hS, hSn]
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  have hy0 : ∀ i, y i 0 = ⟪n, x i⟫ - h := by
    intro i
    have : y i 0 = c 0 + (S.toEuclideanLin (x i)) 0 := rfl
    rw [this, hin]; simp [hc]; ring
  have refl : ∀ i j : Fin 7, x j = x i - (2 * (⟪n, x i⟫ - h)) • n →
      y j = P (-(y i 0)) (y i 1) (y i 2) := by
    intro i j hij
    have e : y j = y i - (2 * (⟪n, x i⟫ - h)) • P 1 0 0 := by
      simp only [hy]; rw [hij, map_sub, map_smul, hSn]; module
    rw [e, ← hy0 i]
    ext l; fin_cases l
    · simp; ring
    · simp
    · simp
  have hne : ∀ i, x i ∉ convexHull ℝ (x '' (Set.univ \ {i})) := fun i =>
    convexIndependent_iff_notMem_convexHull_sdiff.1 hx i Set.univ
  have hinj : Function.Injective S.toEuclideanLin := by
    intro a b hab
    have e : ⟪a - b, a - b⟫ = (0 : ℝ) := by
      rw [← inner_toEuclideanLin_SO3 hS, map_sub, hab, sub_self, inner_zero_left]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 e)
  have F : Frame y :=
    { h0 := by rw [hy0, h0, sub_self]
      h1 := by rw [hy0, h1, sub_self]
      h2 := by rw [hy0, h2, sub_self]
      h4 := refl 3 4 h4
      h6 := refl 5 6 h6
      ext := ?_
      ins := ?_ }
  · refine hasInwardMotion_of_hasInwardMotion_image_rotation S hS _ ?_
    refine hasInwardMotion_of_hasInwardMotion_image_add c _ ?_
    rw [image_image, image_image]
    exact F.hasInwardMotion
  · intro i j k l m hj hk hl hm' a b c' d ha hb hc' hd hs he
    apply hne i
    have e : x i = a • x j + b • x k + c' • x l + d • x m := by
      apply hinj
      have : c + S.toEuclideanLin (x i) = c + S.toEuclideanLin
          (a • x j + b • x k + c' • x l + d • x m) := by
        have e2 : c = (a + b + c' + d) • c := by rw [hs, one_smul]
        refine he.trans ?_
        simp only [hy, map_add, map_smul]
        conv_rhs => rw [e2]
        module
      exact add_left_cancel this
    have mem : ∀ t : Fin 7, t ≠ i → x t ∈ convexHull ℝ (x '' (Set.univ \ {i})) := fun t ht =>
      subset_convexHull ℝ _ ⟨t, ⟨Set.mem_univ _, ht⟩, rfl⟩
    have := (convex_convexHull ℝ (x '' (Set.univ \ {i}))).sum_mem (t := (univ : Finset (Fin 4)))
      (w := ![a, b, c', d]) (z := ![x j, x k, x l, x m])
      (by intro t _; fin_cases t <;> assumption) (by simpa [Fin.sum_univ_four] using hs)
      (by intro t _; fin_cases t
          exacts [mem j hj, mem k hk, mem l hl, mem m hm'])
    rw [e]
    simpa [Fin.sum_univ_four] using this
  · intro α β m hab hall
    obtain ⟨u, hu⟩ : ∃ u, S.toEuclideanLin u = P 0 α β :=
      (LinearMap.injective_iff_surjective.1 hinj) _
    have hv : ∀ i, ⟪u, x i⟫ = α * y i 1 + β * y i 2 := by
      intro i
      have e1 : y i 1 = (S.toEuclideanLin (x i)) 1 := by
        have : y i 1 = c 1 + (S.toEuclideanLin (x i)) 1 := rfl
        rw [this]; simp [hc]
      have e2 : y i 2 = (S.toEuclideanLin (x i)) 2 := by
        have : y i 2 = c 2 + (S.toEuclideanLin (x i)) 2 := rfl
        rw [this]; simp [hc]
      rw [← inner_toEuclideanLin_SO3 hS, hu, e1, e2]
      simp [PiLp.inner_apply, Fin.sum_univ_three]
      ring
    have hu0 : u ≠ 0 := by
      rintro rfl
      rw [map_zero] at hu
      have a1 := congrArg (fun z : ℝ³ => z 1) hu
      have a2 := congrArg (fun z : ℝ³ => z 2) hu
      simp at a1 a2
      rcases hab with h | h
      exacts [h a1.symm, h a2.symm]
    have key := SymLim.lt_of_mem_interior hm (innerSL ℝ (-u)) (-u)
      (by simpa using real_inner_self_pos.2 hu0) (m := -m)
      (SymLim.hull_le _ fun i => by simp only [innerSL_apply_apply, inner_neg_left]; linarith [hall i, hv i])
    have e6 : ⟪u, x 6⟫ = ⟪u, x 5⟫ := by
      rw [hv, hv, refl 5 6 h6]; simp
    have : ⟪u, midpoint ℝ (x 5) (x 6)⟫ = ⟪u, x 5⟫ := by
      rw [midpoint_eq_smul_add, inner_smul_right, inner_add_right, e6]; norm_num; ring
    simp only [innerSL_apply_apply, inner_neg_left, this, hv] at key
    linarith

theorem mirrorWithThreeVerticesIsLocallyRupert (x : Fin 7 → ℝ³) (n : ℝ³) (h : ℝ)
    (hx : ConvexIndependent ℝ x) (hn : ‖n‖ = 1)
    (h0 : ⟪n, x 0⟫ = h) (h1 : ⟪n, x 1⟫ = h) (h2 : ⟪n, x 2⟫ = h)
    (h4 : x 4 = x 3 - (2 * (⟪n, x 3⟫ - h)) • n) (h6 : x 6 = x 5 - (2 * (⟪n, x 5⟫ - h)) • n)
    (hm : midpoint ℝ (x 5) (x 6) ∈ interior (convexHull ℝ (Set.range x))) :
    IsLocallyRupert (univ.image x) :=
  (hasInwardMotion_of_mirror hx hn h0 h1 h2 h4 h6 hm).isLocallyRupert

theorem _root_.MinimalityExtra.mirrorWithThreeVerticesIsLocallyRupert :
    MinimalityExtra.MirrorWithThreeVerticesIsLocallyRupert :=
  _root_.MinimalityExtra.MirrorThree.mirrorWithThreeVerticesIsLocallyRupert

end MinimalityExtra.MirrorThree
