module

public import MinimalityExtra.OnlyGlobal
public import MinimalityExtra.StrictSeptViews1
public import MinimalityExtra.StrictSeptViews2
public import MinimalityExtra.StrictSeptViews3
public import MinimalityExtra.RobustCriterion
public import MinimalityExtra.StrictSeptRupert
import MinimalityExtra.RupertStable

/-!
# A solid with seven vertices that has only global passages

The solid `strict7_sept` is Rupert (`MinimalityExtra.strict7SeptIsRupert`). It is rigid to first order at
every view: The certificates in the files `StrictSeptViews1` to `StrictSeptViews3` cover the views `u` with
`|u₀|, |u₁| ≤ u₂`, for the solid and for the two solids with cyclically permuted coordinates, and `u` can
be replaced by `-u`. So it is not locally Rupert, and both facts hold for all solids near it.
-/

@[expose] public section

namespace MinimalityExtra
open scoped RealInnerProductSpace

namespace ViewCover

theorem cover {S : List V3} (h0 : Good S [] (-2048, -2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048))
    (h1 : Good S [] (2048, 2048, 2048) (2048, -2048, 2048) (-2048, 2048, 2048))
    {x y z w0 w1 w2 t0 t1 t2 : ℝ} (hz : 0 < z) (hx : |x| ≤ z) (hy : |y| ≤ z)
    (hB : Bad S x y z w0 w1 w2 t0 t1 t2) : w0 = 0 ∧ w1 = 0 ∧ w2 = 0 := by
  rw [abs_le] at hx hy
  rcases le_total (x + y) 0 with h | h
  · refine h0 (-(x + y) / 4096) ((z + x) / 4096) ((z + y) / 4096) x y z w0 w1 w2 t0 t1 t2 (by linarith)
      (by linarith) (by linarith) hz ?_ ?_ ?_ hB (by simp) <;> push_cast <;> ring
  · refine h1 ((x + y) / 4096) ((z - y) / 4096) ((z - x) / 4096) x y z w0 w1 w2 t0 t1 t2 (by linarith)
      (by linarith) (by linarith) hz ?_ ?_ ?_ hB (by simp) <;> push_cast <;> ring

/-- The vertices of `strict7_sept`. -/
noncomputable abbrev sept : Fin 7 → ℝ³ :=
  ![!₂[-112/125, 157/500, 311/1000], !₂[157/500, -179/200, 39/125], !₂[63/200, 31/100, -897/1000], !₂[331/500, 47/1000, 11/200], !₂[1/25, 329/500, 29/500], !₂[11/250, 53/1000, 327/500], !₂[-477/1000, -487/1000, -123/250]]

theorem inner3 (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- A motion without an outward direction at the view `u` is bad for the integer points. The coordinates
are permuted by `k ↦ e k`. -/
theorem bad_of {S : List V3} (hl : S.length = 7) {i0 i1 i2 : Fin 3}
    (hc : (i0 = 0 ∧ i1 = 1 ∧ i2 = 2) ∨ (i0 = 1 ∧ i1 = 2 ∧ i2 = 0) ∨ (i0 = 2 ∧ i1 = 0 ∧ i2 = 1))
    (hS : ∀ i : Fin 7, ((S.getD i (0, 0, 0)).1 : ℝ) = 1000 * sept i i0 ∧
      ((S.getD i (0, 0, 0)).2.1 : ℝ) = 1000 * sept i i1 ∧ ((S.getD i (0, 0, 0)).2.2 : ℝ) = 1000 * sept i i2)
    {u ω τ : ℝ³} (h : ∀ m : ℝ³, ⟪m, u⟫ = 0 → ∃ i, (∀ j, ⟪m, sept j⟫ ≤ ⟪m, sept i⟫) ∧
      ⟪m, cross ω (sept i) + τ⟫ ≤ 0) {s : ℝ} (hs : s ≠ 0) :
    Bad S (s * u i0) (s * u i1) (s * u i2) (ω i0) (ω i1) (ω i2) (1000 * τ i0) (1000 * τ i1) (1000 * τ i2) := by
  intro m0 m1 m2 hm
  have hm' : m0 * u i0 + m1 * u i1 + m2 * u i2 = 0 :=
    (mul_eq_zero.mp (by linear_combination hm : s * (m0 * u i0 + m1 * u i1 + m2 * u i2) = 0)).resolve_left hs
  obtain ⟨m, e0, e1, e2⟩ : ∃ m : ℝ³, m i0 = m0 ∧ m i1 = m1 ∧ m i2 = m2 := by
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨!₂[m0, m1, m2], rfl, rfl, rfl⟩
    · exact ⟨!₂[m2, m0, m1], rfl, rfl, rfl⟩
    · exact ⟨!₂[m1, m2, m0], rfl, rfl, rfl⟩
  have hin : ∀ b : ℝ³, ⟪m, b⟫ = m0 * b i0 + m1 * b i1 + m2 * b i2 := by
    intro b
    rw [inner3, ← e0, ← e1, ← e2]
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring
  obtain ⟨i, hi, hle⟩ := h m (by rw [hin]; exact hm')
  refine ⟨i, by rw [hl]; exact i.2, fun j hj => ?_, ?_⟩
  · rw [hl] at hj
    have := hi ⟨j, hj⟩
    obtain ⟨a0, a1, a2⟩ := hS ⟨j, hj⟩
    obtain ⟨b0, b1, b2⟩ := hS i
    simp only at a0 a1 a2
    rw [hin, hin] at this
    rw [a0, a1, a2, b0, b1, b2]
    linarith
  · obtain ⟨b0, b1, b2⟩ := hS i
    have e : spd m0 m1 m2 (ω i0) (ω i1) (ω i2) (1000 * τ i0) (1000 * τ i1) (1000 * τ i2)
        (S.getD i (0, 0, 0)) = 1000 * ⟪m, cross ω (sept i) + τ⟫ := by
      rw [spd, b0, b1, b2, hin]
      rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp only [cross, PiLp.add_apply, Matrix.cons_val] <;> ring
    rw [e]
    linarith

theorem points0 (i : Fin 7) : ((S0.getD i (0, 0, 0)).1 : ℝ) = 1000 * sept i 1 ∧
    ((S0.getD i (0, 0, 0)).2.1 : ℝ) = 1000 * sept i 2 ∧ ((S0.getD i (0, 0, 0)).2.2 : ℝ) = 1000 * sept i 0 := by
  fin_cases i <;> norm_num [S0, sept]
theorem points1 (i : Fin 7) : ((S1.getD i (0, 0, 0)).1 : ℝ) = 1000 * sept i 2 ∧
    ((S1.getD i (0, 0, 0)).2.1 : ℝ) = 1000 * sept i 0 ∧ ((S1.getD i (0, 0, 0)).2.2 : ℝ) = 1000 * sept i 1 := by
  fin_cases i <;> norm_num [S1, sept]
theorem points2 (i : Fin 7) : ((S2.getD i (0, 0, 0)).1 : ℝ) = 1000 * sept i 0 ∧
    ((S2.getD i (0, 0, 0)).2.1 : ℝ) = 1000 * sept i 1 ∧ ((S2.getD i (0, 0, 0)).2.2 : ℝ) = 1000 * sept i 2 := by
  fin_cases i <;> norm_num [S2, sept]

/-- A sign makes the largest coordinate positive. -/
theorem exists_sign {a b c : ℝ} (hc : c ≠ 0) (ha : |a| ≤ |c|) (hb : |b| ≤ |c|) :
    ∃ s : ℝ, s ≠ 0 ∧ 0 < s * c ∧ |s * a| ≤ s * c ∧ |s * b| ≤ s * c := by
  rcases hc.lt_or_gt with h | h
  · rw [abs_of_neg h] at ha hb
    exact ⟨-1, by norm_num, by linarith, by simpa using ha, by simpa using hb⟩
  · rw [abs_of_pos h] at ha hb
    exact ⟨1, one_ne_zero, by linarith, by simpa using ha, by simpa using hb⟩

end ViewCover

open ViewCover

theorem strict7SeptIsRigid : Strict7SeptIsRigid := by
  intro u ω τ hu hω
  by_contra hcon
  have h : ∀ m : ℝ³, ⟪m, u⟫ = 0 → ∃ i, (∀ j, ⟪m, sept j⟫ ≤ ⟪m, sept i⟫) ∧ ⟪m, cross ω (sept i) + τ⟫ ≤ 0 := by
    intro m hm
    by_contra hc
    push Not at hc
    exact hcon ⟨m, hm, hc⟩
  have hu' : ¬ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0) := fun ⟨a, b, c⟩ => hu (by ext i; fin_cases i <;> simp [a, b, c])
  have hω' : ¬ (ω 0 = 0 ∧ ω 1 = 0 ∧ ω 2 = 0) := fun ⟨a, b, c⟩ => hω (by ext i; fin_cases i <;> simp [a, b, c])
  have pos : ∀ {a b c : ℝ}, |a| ≤ |c| → |b| ≤ |c| → c = 0 → a = 0 ∧ b = 0 := by
    rintro a b c ha hb rfl
    rw [abs_zero] at ha hb
    exact ⟨abs_nonpos_iff.mp ha, abs_nonpos_iff.mp hb⟩
  have h3 : (|u 0| ≤ |u 2| ∧ |u 1| ≤ |u 2|) ∨ (|u 1| ≤ |u 0| ∧ |u 2| ≤ |u 0|) ∨ (|u 2| ≤ |u 1| ∧ |u 0| ≤ |u 1|) := by
    grind
  rcases h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨s, hs, p, q, r⟩ := exists_sign (fun hc => hu' ⟨(pos ha hb hc).1, (pos ha hb hc).2, hc⟩) ha hb
    exact hω' (cover root20 root21 p q r (bad_of rfl (by decide) points2 h hs))
  · obtain ⟨s, hs, p, q, r⟩ := exists_sign (fun hc => hu' ⟨hc, (pos ha hb hc).1, (pos ha hb hc).2⟩) ha hb
    obtain ⟨a, b, c⟩ := cover root00 root01 p q r (bad_of rfl (by decide) points0 h hs)
    exact hω' ⟨c, a, b⟩
  · obtain ⟨s, hs, p, q, r⟩ := exists_sign (fun hc => hu' ⟨(pos ha hb hc).2, hc, (pos ha hb hc).1⟩) ha hb
    obtain ⟨a, b, c⟩ := cover root10 root11 p q r (bad_of rfl (by decide) points1 h hs)
    exact hω' ⟨b, c, a⟩

theorem strict7SeptHasOnlyGlobalPassages : Strict7SeptHasOnlyGlobalPassages := by
  obtain ⟨δ, hδ, hc⟩ := rupertHasClearance _ strict7SeptIsRupert
  obtain ⟨ε, hε, hl⟩ := rigidIsNotLocallyRupert 7 _ (by norm_num) strict7SeptIsRigid
  refine ⟨min ε (δ / 3), lt_min hε (by positivity), fun w hw => ⟨?_, hl w fun i => (hw i).trans_le (min_le_left _ _)⟩⟩
  have hd : ∀ i, dist (w i) (sept i) ≤ δ / 3 := fun i => by
    rw [dist_eq_norm]; exact ((hw i).trans_le (min_le_right _ _)).le
  refine clearanceStable' _ _ δ (δ / 3) (δ / 3) hc ?_ ?_ (by linarith)
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨sept i, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))), hd i⟩
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨w i, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))), by rw [dist_comm]; exact hd i⟩

end MinimalityExtra
