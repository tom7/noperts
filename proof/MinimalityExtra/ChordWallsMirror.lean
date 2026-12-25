module

public import MinimalityExtra.ChordWalls

/-!
# The two metric walls in space, and for solids of type 34 with a mirror

* `isLocallyRupert_of_perpendicular_chords`: `ChordWalls.isLocallyRupert_of_chordWalls` for a plane
  in general position.
* `isLocallyRupert_of_nested_chords`: if the chord over `A` is not lower at the upper end than the
  chord over `B`, and not lower at the lower end, no metric condition is left.
* `chordWalls_of_mirror`: what follows for a solid of type 34 with a mirror that is not locally
  Rupert. `chords_ne_of_mirror`: its two chords have different lengths.
-/

@[expose] public section

namespace MinimalityExtra.ChordWalls

open scoped RealInnerProductSpace
open Minimality hiding pt
open MinimalityExtra.SliceMirror Simplicial MinimalityExtra.ThreefoldNormalForm

/-! ## Both orientations -/

theorem dot_refl_sub (p q r s : ℝ × ℝ) :
    dot (refl p - refl q) (refl r - refl s) = dot (p - q) (r - s) := by
  simp only [dot, SliceMirror.refl, Prod.fst_sub, Prod.snd_sub]; ring

open Classical in
theorem image_reflSpace_chordSolid (T S R B A : ℝ × ℝ) (b₁ b₂ a₁ a₂ : ℝ) :
    (chordSolid T S R B A b₁ b₂ a₁ a₂).image (fun x => (0 : ℝ³) + (1 : ℝ) • reflSpace x) =
      chordSolid (refl T) (refl S) (refl R) (refl B) (refl A) b₁ b₂ a₁ a₂ := by
  simp only [chordSolid, Finset.image_insert, Finset.image_singleton, zero_add, one_smul,
    reflSpace_pt]

/-- `isLocallyRupert_of_chordWalls` for a pentagon that turns left or right. -/
theorem isLocallyRupert_of_chordWalls' {T S A R B : ℝ × ℝ} {b₁ b₂ a₁ a₂ d : ℝ}
    (hP : EitherPentagon T S A R B) (hb : 0 < b₁) (ha : 0 < a₂) (hb' : -b₁ < b₂) (ha' : -a₂ < a₁)
    (hd : 0 ≤ d) (hd1 : b₂ - a₂ ≤ d) (hd2 : a₁ - b₁ ≤ d)
    (hL : b₁ * d < dot (A - B) (T - B) ∨ b₁ * d < dot (A - B) (R - B))
    (hH : dot (A - B) (S - B) < dot (A - B) (A - B) - a₂ * d ∨
      dot (A - B) (R - B) < dot (A - B) (A - B) - a₂ * d) :
    IsLocallyRupert (chordSolid T S R B A b₁ b₂ a₁ a₂) := by
  classical
  rcases hP with hP | hP
  · exact isLocallyRupert_of_chordWalls hP hb ha hb' ha' hd hd1 hd2 hL hH
  · have h := isLocallyRupert_of_chordWalls hP hb ha hb' ha' hd hd1 hd2
      (by simpa only [dot_refl_sub] using hL) (by simpa only [dot_refl_sub] using hH)
    have := isLocallyRupert_image_isometry reflSpace (r := 1) one_ne_zero 0 h
    rw [image_reflSpace_chordSolid] at this
    simpa only [SliceMirror.refl, neg_neg, Prod.mk.eta] using this

/-- If `d = 0`, both conditions follow from the order of the points: The diagonals `TR` and `SR`
cross `BA`. -/
theorem diagonals_cross {T S A R B : ℝ × ℝ} (hP : Pentagon T S A R B) :
    (0 < dot (A - B) (T - B) ∨ 0 < dot (A - B) (R - B)) ∧
      (dot (A - B) (S - B) < dot (A - B) (A - B) ∨
        dot (A - B) (R - B) < dot (A - B) (A - B)) := by
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := hP
  have hD : 0 < dot (A - B) (A - B) := by
    have h0 : 0 ≤ dot (A - B) (A - B) := by
      simp only [dot]; nlinarith [mul_self_nonneg (A - B).1, mul_self_nonneg (A - B).2]
    refine h0.lt_of_ne fun h => h024.ne' ?_
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at h
    have e1 : A.1 - B.1 = 0 := by
      nlinarith [mul_self_nonneg (A.1 - B.1), mul_self_nonneg (A.2 - B.2)]
    have e2 : A.2 - B.2 = 0 := by
      nlinarith [mul_self_nonneg (A.1 - B.1), mul_self_nonneg (A.2 - B.2)]
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]
    linear_combination (B.2 - T.2) * e1 - (B.1 - T.1) * e2
  constructor
  · by_contra h
    push Not at h
    have e : orient A R B * dot (A - B) (T - B) + orient T A B * dot (A - B) (R - B) =
        orient T R B * dot (A - B) (A - B) := by
      simp only [dot, orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    have g1 := mul_nonneg h234.le (neg_nonneg.2 h.1)
    have g2 := mul_nonneg h024.le (neg_nonneg.2 h.2)
    have g3 := mul_pos h034 hD
    linarith
  · by_contra h
    push Not at h
    have e : orient A R B * (dot (A - B) (A - B) - dot (A - B) (S - B)) +
        orient S A B * (dot (A - B) (A - B) - dot (A - B) (R - B)) =
        orient S A R * dot (A - B) (A - B) := by
      simp only [dot, orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    have g1 := mul_nonneg h234.le (sub_nonneg.2 h.1)
    have g2 := mul_nonneg h124.le (sub_nonneg.2 h.2)
    have g3 := mul_pos h123 hD
    linarith

theorem diagonals_cross' {T S A R B : ℝ × ℝ} (hP : EitherPentagon T S A R B) :
    (0 < dot (A - B) (T - B) ∨ 0 < dot (A - B) (R - B)) ∧
      (dot (A - B) (S - B) < dot (A - B) (A - B) ∨
        dot (A - B) (R - B) < dot (A - B) (A - B)) := by
  rcases hP with hP | hP
  · exact diagonals_cross hP
  · simpa only [dot_refl_sub] using diagonals_cross hP

/-! ## A plane in general position -/

theorem det4_add (a b c m : ℝ³) :
    det4 a b c (a + m) = MinimalityExtra.det3 (b - a) (c - a) m := by
  simp only [det4, MinimalityExtra.det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial]
  simp
  ring

/-- Coordinates in which the plane through `p 0` with normal `n` is `x = 0`. -/
theorem exists_frame {p : ZMod 5 → ℝ³} {n m : ℝ³} (hn : ‖n‖ = 1) (h0 : ∀ i, ⟪n, p i - p 0⟫ = 0)
    (hc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < MinimalityExtra.det3 (p (i + 1) - p i) (p j - p i) m) :
    ∃ (Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (q : ZMod 5 → ℝ × ℝ), Φ (EuclideanSpace.single 0 1) = n ∧
      (∀ i, p i = p 0 + Φ (pt 0 (q i))) ∧ EitherPentagon (q 1) (q 2) (q 3) (q 4) (q 0) := by
  set e : ℝ³ := EuclideanSpace.single 0 1 with he
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³, Φ e = n :=
    ⟨(Submodule.span ℝ {e - n})ᗮ.reflection, Submodule.reflection_sub (by simp [he, hn])⟩
  let y : ZMod 5 → ℝ³ := fun i => Φ.symm (p i - p 0)
  have hy : ∀ i, Φ (y i) = p i - p 0 := fun i => Φ.apply_symm_apply _
  have first : ∀ i, y i 0 = 0 := by
    intro i
    have h1 := Φ.inner_map_map e (y i)
    rw [hΦ, hy, h0, he, EuclideanSpace.inner_single_left] at h1
    simpa using h1.symm
  let q : ZMod 5 → ℝ × ℝ := fun i => (y i 1, y i 2)
  have yq : ∀ i, y i = pt 0 (q i) := by
    intro i; ext l
    fin_cases l
    · exact first i
    · rfl
    · rfl
  have hp : ∀ i, p i = p 0 + Φ (pt 0 (q i)) := by
    intro i; rw [← yq, hy]; abel
  refine ⟨Φ, q, hΦ, hp, ?_⟩
  obtain ⟨D, -, hdet⟩ := det4_isometry Φ (p 0)
  have key : ∀ i j k, MinimalityExtra.det3 (p j - p i) (p k - p i) m =
      D * (Φ.symm m) 0 * orient (q i) (q j) (q k) := by
    intro i j k
    have h := hdet (pt 0 (q i)) (pt 0 (q j)) (pt 0 (q k)) (pt 0 (q i) + Φ.symm m)
    have e1 : Φ (pt 0 (q i) + Φ.symm m) + p 0 = p i + m := by
      rw [map_add, Φ.apply_symm_apply, hp i]; abel
    rw [e1, add_comm _ (p 0), ← hp, add_comm _ (p 0), ← hp, add_comm _ (p 0), ← hp, det4_add,
      det4_add] at h
    rw [h]
    simp only [MinimalityExtra.det3, pt, orient, det2, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Prod.fst_sub,
      Prod.snd_sub]
    ring
  set E := D * (Φ.symm m) 0 with hE
  have c : ∀ a b c : ℝ × ℝ, orient a b c = orient b c a := by
    intro a b c; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have g : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < E * orient (q i) (q (i + 1)) (q j) := by
    intro i j h1 h2; rw [← key]; exact hc i j h1 h2
  have g012 : 0 < E * orient (q 1) (q 2) (q 3) := g 1 3 (by decide) (by decide)
  have g013 : 0 < E * orient (q 1) (q 2) (q 4) := g 1 4 (by decide) (by decide)
  have g014 : 0 < E * orient (q 1) (q 2) (q 0) := g 1 0 (by decide) (by decide)
  have g023 : 0 < E * orient (q 1) (q 3) (q 4) := by rw [c]; exact g 3 1 (by decide) (by decide)
  have g024 : 0 < E * orient (q 1) (q 3) (q 0) := by rw [← c]; exact g 0 3 (by decide) (by decide)
  have g034 : 0 < E * orient (q 1) (q 4) (q 0) := by rw [c]; exact g 4 1 (by decide) (by decide)
  have g123 : 0 < E * orient (q 2) (q 3) (q 4) := g 2 4 (by decide) (by decide)
  have g124 : 0 < E * orient (q 2) (q 3) (q 0) := g 2 0 (by decide) (by decide)
  have g134 : 0 < E * orient (q 2) (q 4) (q 0) := by rw [c]; exact g 4 2 (by decide) (by decide)
  have g234 : 0 < E * orient (q 3) (q 4) (q 0) := g 3 0 (by decide) (by decide)
  rcases lt_trichotomy E 0 with h | h | h
  · right
    have f : ∀ {a b c : ℝ × ℝ}, 0 < E * orient a b c → 0 < orient (refl a) (refl b) (refl c) := by
      intro a b c h'
      rw [orient_refl]
      exact neg_pos.2 (lt_of_not_ge fun g' =>
        absurd (mul_nonpos_of_nonpos_of_nonneg h.le g') (not_le.2 h'))
    exact ⟨f g012, f g013, f g014, f g023, f g024, f g034, f g123, f g124, f g134, f g234⟩
  · rw [h, zero_mul] at g012; exact absurd g012 (lt_irrefl _)
  · left
    have f : ∀ {a b c : ℝ × ℝ}, 0 < E * orient a b c → 0 < orient a b c :=
      fun h' => (mul_pos_iff_of_pos_left h).1 h'
    exact ⟨f g012, f g013, f g014, f g023, f g024, f g034, f g123, f g124, f g134, f g234⟩

theorem pt_eq (x : ℝ) (p : ℝ × ℝ) :
    pt x p = x • EuclideanSpace.single 0 1 + pt 0 p := by
  ext i; fin_cases i <;> simp [pt]

theorem pt_sub (p q : ℝ × ℝ) : pt 0 p - pt 0 q = pt 0 (p - q) := by
  ext i; fin_cases i <;> simp [pt]

theorem inner_pt_zero (p q : ℝ × ℝ) : ⟪pt 0 p, pt 0 q⟫ = dot p q := by
  simp only [pt, dot, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

theorem inner_frame (Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (o : ℝ³) (p q r s : ℝ × ℝ) :
    ⟪(o + Φ (pt 0 p)) - (o + Φ (pt 0 q)), (o + Φ (pt 0 r)) - (o + Φ (pt 0 s))⟫ =
      dot (p - q) (r - s) := by
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← map_sub, ← map_sub, Φ.inner_map_map,
    pt_sub, pt_sub, inner_pt_zero]

open Classical in
theorem image_chordSolid (Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (o : ℝ³) (T S R B A : ℝ × ℝ) (b₁ b₂ a₁ a₂ : ℝ) :
    (chordSolid T S R B A b₁ b₂ a₁ a₂).image (fun x => o + (1 : ℝ) • Φ x) =
      {o + Φ (pt 0 T), o + Φ (pt 0 S), o + Φ (pt 0 R),
        o + Φ (pt 0 B) - b₁ • Φ (EuclideanSpace.single 0 1),
        o + Φ (pt 0 B) + b₂ • Φ (EuclideanSpace.single 0 1),
        o + Φ (pt 0 A) - a₁ • Φ (EuclideanSpace.single 0 1),
        o + Φ (pt 0 A) + a₂ • Φ (EuclideanSpace.single 0 1)} := by
  have m : ∀ x p, o + (1 : ℝ) • Φ (pt x p) =
      o + Φ (pt 0 p) + x • Φ (EuclideanSpace.single 0 1) := by
    intro x p; rw [pt_eq x p, map_add, map_smul]; module
  simp only [chordSolid, Finset.image_insert, Finset.image_singleton, m, neg_smul, zero_smul,
    add_zero, ← sub_eq_add_neg]

open Classical in
/-- **The two walls.** The points `p 0, …, p 4` of a plane with unit normal `n` are a strictly convex
pentagon in this order. The solid is the hull of `p 1`, `p 2`, `p 4` and of two chords perpendicular
to the plane, over `p 0` and over `p 3`. (`m` only fixes the orientation; it can be `n` or `-n`.) -/
theorem isLocallyRupert_of_perpendicular_chords (p : ZMod 5 → ℝ³) (n m : ℝ³) (b₁ b₂ a₁ a₂ d : ℝ)
    (hn : ‖n‖ = 1) (h0 : ∀ i, ⟪n, p i - p 0⟫ = 0)
    (hc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < MinimalityExtra.det3 (p (i + 1) - p i) (p j - p i) m)
    (hb : 0 < b₁) (ha : 0 < a₂) (hb' : -b₁ < b₂) (ha' : -a₂ < a₁) (hd : 0 ≤ d)
    (hd1 : b₂ - a₂ ≤ d) (hd2 : a₁ - b₁ ≤ d)
    (hL : b₁ * d < ⟪p 3 - p 0, p 1 - p 0⟫ ∨ b₁ * d < ⟪p 3 - p 0, p 4 - p 0⟫)
    (hH : ⟪p 3 - p 0, p 2 - p 0⟫ < ‖p 3 - p 0‖ ^ 2 - a₂ * d ∨
      ⟪p 3 - p 0, p 4 - p 0⟫ < ‖p 3 - p 0‖ ^ 2 - a₂ * d) :
    IsLocallyRupert {p 1, p 2, p 4, p 0 - b₁ • n, p 0 + b₂ • n, p 3 - a₁ • n, p 3 + a₂ • n} := by
  obtain ⟨Φ, q, hΦ, hp, hP⟩ := exists_frame hn h0 hc
  have ip : ∀ i j, ⟪p i - p 0, p j - p 0⟫ = dot (q i - q 0) (q j - q 0) := by
    intro i j
    have := inner_frame Φ (p 0) (q i) (q 0) (q j) (q 0)
    rwa [← hp, ← hp, ← hp] at this
  rw [← real_inner_self_eq_norm_sq] at hH
  simp only [ip] at hL hH
  have := isLocallyRupert_image_isometry Φ (r := 1) one_ne_zero (p 0)
    (isLocallyRupert_of_chordWalls' hP hb ha hb' ha' hd hd1 hd2 hL hH)
  rwa [image_chordSolid, hΦ, ← hp, ← hp, ← hp, ← hp, ← hp] at this

open Classical in
/-- **Chords that are shifted against each other, or equal.** The case `d = 0`: Of the two chords, the one
over `p 0` reaches at least as far down, and the one over `p 3` at least as far up. Then no other
condition is necessary. -/
theorem isLocallyRupert_of_nested_chords (p : ZMod 5 → ℝ³) (n m : ℝ³) (b₁ b₂ a₁ a₂ : ℝ)
    (hn : ‖n‖ = 1) (h0 : ∀ i, ⟪n, p i - p 0⟫ = 0)
    (hc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < MinimalityExtra.det3 (p (i + 1) - p i) (p j - p i) m)
    (hb : 0 < b₁) (ha : 0 < a₂) (hb' : -b₁ < b₂) (ha' : -a₂ < a₁) (h1 : b₂ ≤ a₂) (h2 : a₁ ≤ b₁) :
    IsLocallyRupert {p 1, p 2, p 4, p 0 - b₁ • n, p 0 + b₂ • n, p 3 - a₁ • n, p 3 + a₂ • n} := by
  obtain ⟨Φ, q, hΦ, hp, hP⟩ := exists_frame hn h0 hc
  have := isLocallyRupert_image_isometry Φ (r := 1) one_ne_zero (p 0)
    (isLocallyRupert_of_chordWalls' hP hb ha hb' ha' le_rfl (sub_nonpos.2 h1) (sub_nonpos.2 h2)
      (by simpa only [mul_zero] using (diagonals_cross' hP).1)
      (by simpa only [mul_zero, sub_zero] using (diagonals_cross' hP).2))
  rwa [image_chordSolid, hΦ, ← hp, ← hp, ← hp, ← hp, ← hp] at this

/-! ## Type 34 with a mirror -/

theorem mirrorSolid_eq (T S R B A : ℝ × ℝ) (b α : ℝ) :
    mirrorSolid T S R B A b α = chordSolid T S R B A |b| |b| |α| |α| := by
  ext y
  simp only [mirrorSolid, chordSolid, Finset.mem_insert, Finset.mem_singleton]
  rcases abs_choice α with h | h <;> rcases abs_choice b with h' | h' <;> rw [h, h'] <;>
    (try simp only [neg_neg]) <;> tauto

/-- The walls for a solid with a mirror that is not locally Rupert, in coordinates. -/
theorem chordWalls_of_mirrorSolid {T S A R B : ℝ × ℝ} {b α : ℝ} (hP : EitherPentagon T S A R B)
    (hb : b ≠ 0) (hα : α ≠ 0) (hN : ¬ IsLocallyRupert (mirrorSolid T S R B A b α)) :
    |α| ≠ |b| ∧
    ((dot (A - B) (T - B) ≤ |b| * |(|α| - |b|)| ∧ dot (A - B) (R - B) ≤ |b| * |(|α| - |b|)|) ∨
    (dot (A - B) (A - B) - |α| * |(|α| - |b|)| ≤ dot (A - B) (S - B) ∧
      dot (A - B) (A - B) - |α| * |(|α| - |b|)| ≤ dot (A - B) (R - B))) := by
  have hb0 := abs_pos.2 hb
  have ha0 := abs_pos.2 hα
  have wall : (dot (A - B) (T - B) ≤ |b| * |(|α| - |b|)| ∧
        dot (A - B) (R - B) ≤ |b| * |(|α| - |b|)|) ∨
      (dot (A - B) (A - B) - |α| * |(|α| - |b|)| ≤ dot (A - B) (S - B) ∧
        dot (A - B) (A - B) - |α| * |(|α| - |b|)| ≤ dot (A - B) (R - B)) := by
    by_contra h
    rw [not_or, not_and_or, not_and_or, not_le, not_le, not_le, not_le] at h
    refine hN ?_
    rw [mirrorSolid_eq]
    refine isLocallyRupert_of_chordWalls' hP hb0 ha0 (by linarith) (by linarith) (abs_nonneg _)
      ?_ (le_abs_self _) h.1 h.2
    rw [abs_sub_comm]; exact le_abs_self _
  refine ⟨fun h => ?_, wall⟩
  rw [h, sub_self, abs_zero, mul_zero, sub_zero] at wall
  obtain ⟨c1, c2⟩ := diagonals_cross' hP
  rcases wall with w | w
  · rcases c1 with c | c <;> linarith [w.1, w.2]
  · rcases c2 with c | c <;> linarith [w.1, w.2]

/-- Coordinates for a solid of type 34 with a mirror, with the section by the mirror plane. -/
theorem exists_frame_of_mirror {x : Fin 7 → ℝ³} {n o : ℝ³} (hx : HasType 4 x) (hn : ‖n‖ = 1)
    (hm : ∀ i, x ((![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) i) = x i - (2 * ⟪x i - o, n⟫) • n) :
    ∃ (Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (T B0 A0 pB pA : ℝ × ℝ) (b α : ℝ), α * b < 0 ∧
      EitherPentagon T B0 pA A0 pB ∧ ∀ i, x i = o + Φ (mirrorLabel T B0 A0 pB pA b α i) := by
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
      have rn : ∀ p : ℝ × ℝ, SliceMirror.refl (-p) = -refl p := by intro p; simp [SliceMirror.refl]
      have P : ∀ a b c d e : ℝ × ℝ, Pentagon (-a) (-b) (-c) (-d) (-e) → Pentagon a b c d e := by
        intro a b c d e h
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := h
        rw [o'] at g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
        exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
      refine ⟨by rwa [neg_mul_neg] at h1, h2.imp (fun h => P _ _ _ _ _ h.2) (fun h => P _ _ _ _ _ ?_)⟩
      simpa only [rn] using h.2
  refine ⟨Φ, T, B0, A0, pB, pA, b, α, key.1, key.2, fun i => ?_⟩
  rw [← hy, add_comm]; exact hxy i

/-- **The two walls for type 34 with a mirror.** The solid `x` is labelled as in type 34 (possibly
mirrored), and the reflection in the plane through `o` with unit normal `n` fixes `0`, `3`, `6` and
swaps `1, 2` and `4, 5`. Let `mB`, `mA` be the middles and `b`, `a` half the lengths of the two
chords `x 1 x 2` and `x 4 x 5`. If the solid is not locally Rupert, then `a ≠ b`, and it is behind
one of two walls: neither `x 6` nor `x 3` is farther than `b |a - b|` from `mB`, in the sense of
`⟪mA - mB, · - mB⟫`, or neither `x 0` nor `x 3` is farther than `a |a - b|` from `mA`, in the
opposite direction. -/
theorem chordWalls_of_mirror {x : Fin 7 → ℝ³} {n o mB mA : ℝ³} {a b : ℝ} (hx : HasType 4 x)
    (hn : ‖n‖ = 1)
    (hm : ∀ i, x ((![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) i) = x i - (2 * ⟪x i - o, n⟫) • n)
    (hmB : mB = midpoint ℝ (x 1) (x 2)) (hmA : mA = midpoint ℝ (x 4) (x 5))
    (hb : b = dist (x 1) (x 2) / 2) (ha : a = dist (x 4) (x 5) / 2)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    a ≠ b ∧
    ((⟪mA - mB, x 6 - mB⟫ ≤ b * |a - b| ∧ ⟪mA - mB, x 3 - mB⟫ ≤ b * |a - b|) ∨
    (⟪mB - mA, x 0 - mA⟫ ≤ a * |a - b| ∧ ⟪mB - mA, x 3 - mA⟫ ≤ a * |a - b|)) := by
  classical
  obtain ⟨Φ, T, B0, A0, pB, pA, β, α, hαβ, hP, hxy⟩ := exists_frame_of_mirror hx hn hm
  have hβ0 : β ≠ 0 := fun h => by rw [h, mul_zero] at hαβ; exact lt_irrefl _ hαβ
  have hα0 : α ≠ 0 := fun h => by rw [h, zero_mul] at hαβ; exact lt_irrefl _ hαβ
  have hN' : ¬ IsLocallyRupert (mirrorSolid T B0 A0 pB pA β α) := by
    intro h
    refine hN ?_
    have := isLocallyRupert_image_isometry Φ (r := 1) one_ne_zero o h
    rw [← image_mirrorLabel, Finset.image_image] at this
    have e' : ((fun v => o + (1 : ℝ) • Φ v) ∘ mirrorLabel T B0 A0 pB pA β α) = x := by
      funext i; simp [hxy i]
    rwa [e'] at this
  have mid : ∀ (s : ℝ) (p : ℝ × ℝ), midpoint ℝ (o + Φ (pt s p)) (o + Φ (pt (-s) p)) =
      o + Φ (pt 0 p) := by
    intro s p
    rw [midpoint_eq_smul_add, pt_eq s, pt_eq (-s), map_add, map_add, map_smul, map_smul,
      invOf_eq_inv]
    module
  have len : ∀ (s : ℝ) (p : ℝ × ℝ),
      dist (o + Φ (pt s p)) (o + Φ (pt (-s) p)) / 2 = |s| := by
    intro s p
    rw [dist_add_left, Φ.dist_map, dist_eq_norm, pt_eq s, pt_eq (-s)]
    have : s • EuclideanSpace.single 0 1 + pt 0 p - (-s • EuclideanSpace.single 0 1 + pt 0 p) =
        (2 * s) • (EuclideanSpace.single 0 1 : ℝ³) := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_mul]
    simp
  have x0 : x 0 = o + Φ (pt 0 B0) := hxy 0
  have x1 : x 1 = o + Φ (pt β pB) := hxy 1
  have x2 : x 2 = o + Φ (pt (-β) pB) := hxy 2
  have x3 : x 3 = o + Φ (pt 0 A0) := hxy 3
  have x4 : x 4 = o + Φ (pt α pA) := hxy 4
  have x5 : x 5 = o + Φ (pt (-α) pA) := hxy 5
  have x6 : x 6 = o + Φ (pt 0 T) := hxy 6
  rw [x1, x2, mid] at hmB
  rw [x4, x5, mid] at hmA
  rw [x1, x2, len] at hb
  rw [x4, x5, len] at ha
  obtain ⟨h1, h2⟩ := chordWalls_of_mirrorSolid hP hβ0 hα0 hN'
  rw [hmB, hmA, x0, x3, x6, ha, hb]
  simp only [inner_frame]
  have sw : ∀ p : ℝ × ℝ, dot (pB - pA) (p - pA) = dot (pA - pB) (pA - pB) - dot (pA - pB) (p - pB) := by
    intro p; simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring
  rw [sw, sw]
  refine ⟨h1, h2.imp id fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩

end MinimalityExtra.ChordWalls
