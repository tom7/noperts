module

public import MinimalityExtra.ChordWallsMirror
public import MinimalityExtra.AltitudeWall

/-!
# Two chords perpendicular to a mirror, and a pentagon `T B R A S` in it

The solid is the hull of `T`, `S`, `R` in the plane and of the two chords `(±b, B)` and `(±a, A)` perpendicular to it. The pentagon `T B R A S` is convex.

`trapezoid`: if the lines `T B` and `S A` meet on the side of the edge `T S` (`0 < det2 (B - T) (A - S)`), then the solid is locally Rupert.
`parallel`: this is also true if they are parallel.

Why: In the first case there is a direction in the plane such that `B` is the lowest and `A` is the highest point. This is a high chord (`HighChordIsLocallyRupert`). In the second case
look nearly along `T B`. The outline consists of the four ends of the chords and of `T` (or of `S`), and the heights increase from `T` over `(-b, B)` and `(-a, A)` to `(a, A)`.
-/

@[expose] public section

namespace MinimalityExtra.ParallelChords

open scoped RealInnerProductSpace
open Minimality hiding pt
open MinimalityExtra.LexView MinimalityExtra.SliceMirror MinimalityExtra.ThreefoldNormalForm
open MinimalityExtra.ChordWalls (dot dot_refl_sub chordWalls_of_mirrorSolid)

variable {T S R B A v s : ℝ × ℝ} {a b k τ ρ κ : ℝ}

/-! ## The trapezoid -/

/-- A direction `c` such that `B` is the lowest and `A` the highest point of the pentagon. -/
theorem exists_direction (hP : Pentagon T B R A S) (h : 0 < det2 (B - T) (A - S)) :
    ∃ c : ℝ × ℝ, 0 < det2 (B - T) c ∧ 0 < det2 c (R - B) ∧ 0 < det2 (R - A) c ∧ 0 < det2 c (A - S) := by
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := hP
  have a1 : 0 < det2 (B - T) (R - B) := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at h012 ⊢; linarith
  have a2 : 0 < det2 (R - A) (R - B) := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at h123 ⊢; linarith
  have a3 : 0 < det2 (R - A) (A - S) := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at h234 ⊢; linarith
  have small : ∀ x y : ℝ, 0 < x → ∃ ε : ℝ, 0 < ε ∧ 0 < x + ε * y := fun x y hx => by
    refine ⟨x / (2 * (|y| + 1)), by positivity, ?_⟩
    have e : x = x / (2 * (|y| + 1)) * (2 * (|y| + 1)) := by field_simp
    have p : 0 < x / (2 * (|y| + 1)) := by positivity
    have n := neg_abs_le y
    have : 0 < x / (2 * (|y| + 1)) * (2 * (|y| + 1) + y) := mul_pos p (by linarith [abs_nonneg y])
    linarith
  have lin : ∀ (p q r : ℝ × ℝ) (ε : ℝ), det2 p (q + ε • r) = det2 p q + ε * det2 p r ∧ det2 (q + ε • r) p = det2 q p + ε * det2 r p := by
    intro p q r ε; constructor <;> (simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
  have self : ∀ p : ℝ × ℝ, det2 p p = 0 := fun p => by simp only [det2]; ring
  have sw : ∀ p q : ℝ × ℝ, det2 p q = -det2 q p := fun p q => by simp only [det2]; ring
  rcases lt_or_ge 0 (det2 (R - B) (A - S)) with g | g
  · obtain ⟨ε, e0, he⟩ := small _ (det2 (R - A) (B - T)) a2
    refine ⟨(R - B) + ε • (B - T), ?_, ?_, ?_, ?_⟩
    · rw [(lin _ _ _ _).1, self]; linarith
    · rw [(lin _ _ _ _).2, self]; linarith [mul_pos e0 a1]
    · rw [(lin _ _ _ _).1]; exact he
    · rw [(lin _ _ _ _).2]; linarith [mul_pos e0 h]
  · obtain ⟨ε, e0, he⟩ := small _ (det2 (R - A) (B - T)) a3
    refine ⟨(A - S) + ε • (B - T), ?_, ?_, ?_, ?_⟩
    · rw [(lin _ _ _ _).1, self]; linarith
    · rw [(lin _ _ _ _).2, sw]; linarith [mul_pos e0 a1]
    · rw [(lin _ _ _ _).1]; exact he
    · rw [(lin _ _ _ _).2, self]; linarith [mul_pos e0 h]

theorem pt_sub_smul (h x : ℝ) (p : ℝ × ℝ) : pt h p - x • pt 1 (0, 0) = pt (h - x) p := by
  ext i; fin_cases i <;> simp [pt]

theorem pt_add_smul (h x : ℝ) (p : ℝ × ℝ) : pt h p + x • pt 1 (0, 0) = pt (h + x) p := by
  ext i; fin_cases i <;> simp [pt]

theorem pt0_ne {p : ℝ × ℝ} (h : p ≠ 0) : pt 0 p ≠ 0 := by
  intro e
  have e1 := congrArg (fun v : ℝ³ => v 1) e
  have e2 := congrArg (fun v : ℝ³ => v 2) e
  simp [pt] at e1 e2
  exact h (Prod.ext e1 e2)

/-- **The trapezoid.** -/
theorem trapezoid (hP : Pentagon T B R A S) (ha : 0 < a) (hb : 0 < b) (h : 0 < det2 (B - T) (A - S)) : IsLocallyRupert (mirrorSolid T S R B A b a) := by
  classical
  obtain ⟨c, c1, c2, c3, c4⟩ := exists_direction hP h
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := hP
  have H : ∀ p q : ℝ × ℝ, ⟪pt 0 (-c.2, c.1), pt 0 p - pt 0 q⟫ = det2 c (p - q) := by
    intro p q
    simp only [pt, det2, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Prod.fst_sub, Prod.snd_sub]; ring
  have N : ∀ p q : ℝ × ℝ, ⟪pt 1 (0, 0), pt 0 p - pt 0 q⟫ = 0 := by
    intro p q
    simp [pt, PiLp.inner_apply, Fin.sum_univ_three]
  have c0 : c ≠ 0 := by rintro rfl; simp [det2] at c1
  have c0' : (-c.2, c.1) ≠ (0 : ℝ × ℝ) := by
    intro e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp at e1 e2
    exact c0 (Prod.ext e2 e1)
  -- heights over `B`, and under `A`
  have tT : 0 < det2 c (T - B) := by simp only [det2, Prod.fst_sub, Prod.snd_sub] at c1 ⊢; linarith
  have tS : 0 < det2 c (S - B) := by
    have e : orient T B R * det2 c (S - B) = orient B R S * det2 c (T - B) + orient T B S * det2 c (R - B) := by
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    exact pos_of_mul_pos_right (e ▸ add_pos (mul_pos h124 tT) (mul_pos h014 c2)) h012.le
  have tRA : det2 c (R - B) < det2 c (A - B) := by simp only [det2, Prod.fst_sub, Prod.snd_sub] at c3 ⊢; linarith
  have tSA : det2 c (S - B) < det2 c (A - B) := by simp only [det2, Prod.fst_sub, Prod.snd_sub] at c4 ⊢; linarith
  have tTA : det2 c (T - B) < det2 c (A - B) := by
    have e : orient R A S * (det2 c (A - B) - det2 c (T - B)) =
        orient T A S * (det2 c (A - B) - det2 c (R - B)) + orient T R A * (det2 c (A - B) - det2 c (S - B)) := by
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    have := pos_of_mul_pos_right (e ▸ add_pos (mul_pos h034 (sub_pos.2 tRA)) (mul_pos h023 (sub_pos.2 tSA))) h234.le
    linarith
  have key := AltitudeWall.isLocallyRupert_of_high_chord (F := {pt 0 T, pt 0 S, pt 0 R}) (B := pt 0 B) (A := pt 0 A) (n := pt 1 (0, 0))
    (f := pt 0 (-c.2, c.1)) (e := pt 0 c) (b₁ := b) (b₂ := b) (a₁ := a) (a₂ := a)
    ⟨by simp [pt, EuclideanSpace.norm_eq, Fin.sum_univ_three], pt0_ne c0, pt0_ne c0', by simp [pt, PiLp.inner_apply, Fin.sum_univ_three]; ring,
      by simp [pt, PiLp.inner_apply, Fin.sum_univ_three], by simp [pt, PiLp.inner_apply, Fin.sum_univ_three], hb, hb, ha, ha, N _ _,
      by simp [N], by rw [H]; linarith,
      by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> rw [H] <;> left <;> assumption⟩
    (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> rw [H, H] <;> left <;> assumption)
  convert key using 1
  simp only [AltitudeWall.solid, pt_sub_smul, pt_add_smul, zero_sub, zero_add]
  ext y
  simp only [mirrorSolid, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
  tauto

/-! ## Parallel lines

The chords are over `B = T + v` and `A = S + k v`, and the view is `(1, τ v)`, tilted by `(v.2, -v.1)`. -/

theorem det_view (T v s : ℝ × ℝ) (τ h0 h1 h2 c0 c1 c2 y0 y1 y2 : ℝ) :
    Minimality.det3 (pt h1 (T + c1 • v + y1 • s) - pt h0 (T + c0 • v + y0 • s)) (pt h2 (T + c2 • v + y2 • s) - pt h0 (T + c0 • v + y0 • s))
      (pt 1 (τ • v)) =
      det2 v s * (((c1 - h1 * τ) - (c0 - h0 * τ)) * (y2 - y0) - (y1 - y0) * ((c2 - h2 * τ) - (c0 - h0 * τ))) := by
  rw [det3_pt]
  simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem det_tilt (T v s : ℝ × ℝ) (h0 h1 h2 c0 c1 c2 y : ℝ) :
    Minimality.det3 (pt h1 (T + c1 • v + y • s) - pt h0 (T + c0 • v + y • s)) (pt h2 (T + c2 • v + y • s) - pt h0 (T + c0 • v + y • s))
      (pt 0 (v.2, -v.1)) = dot v v * ((h2 - h0) * (c1 - c0) - (h1 - h0) * (c2 - c0)) := by
  rw [det3_pt]
  simp only [dot, orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem inner_view (T v s : ℝ × ℝ) (τ h0 h1 c0 c1 y0 y1 : ℝ) :
    ⟪pt h1 (T + c1 • v + y1 • s) - pt h0 (T + c0 • v + y0 • s), pt 1 (τ • v)⟫ =
      (h1 - h0) + τ * ((c1 - c0) * dot v v + (y1 - y0) * dot v s) := by
  rw [inner_pt]
  simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- **A view near the direction of two parallel sides**, in coordinates. -/
theorem parallel_coords (hD : 0 < det2 v s) (hv : 0 < dot v v) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (k0 : 0 < κ) (k1 : κ < 1)
    (t1 : 1 < b * τ) (t2 : k < a * τ) (t3 : b < τ * dot v v)
    (r1 : ρ < (1 - κ) * (1 + b * τ) + κ * (k + a * τ)) (r2 : (1 - κ) * (1 - b * τ) + κ * (k - a * τ) < ρ)
    (d1 : a - b < τ * ((k - 1) * dot v v + dot v s)) (d2 : b - a < τ * ((k - 1) * dot v v + dot v s) ∨ τ * ((k - 1) * dot v v + dot v s) < b - a) :
    IsLocallyRupert (mirrorSolid T (T + (0 : ℝ) • v + (1 : ℝ) • s) (T + ρ • v + κ • s) (T + (1 : ℝ) • v + (0 : ℝ) • s) (T + k • v + (1 : ℝ) • s) b a) := by
  classical
  refine HasInwardMotion.isLocallyRupert ?_
  have eT : pt 0 T = pt 0 (T + (0 : ℝ) • v + (0 : ℝ) • s) := by simp
  set X := (k - 1) * dot v v + dot v s with hX
  rw [mirrorSolid, eT]
  let r : ZMod 5 → ℝ³ := ![pt b (T + (1 : ℝ) • v + (0 : ℝ) • s), pt 0 (T + (0 : ℝ) • v + (0 : ℝ) • s), pt (-b) (T + (1 : ℝ) • v + (0 : ℝ) • s),
    pt (-a) (T + k • v + (1 : ℝ) • s), pt a (T + k • v + (1 : ℝ) • s)]
  have L0 : ∀ {x y z : ℝ}, 0 < x → LexPos3 x y z := fun h => Or.inl h
  have L1 : ∀ {x y z : ℝ}, x = 0 → 0 < y → LexPos3 x y z := fun h h' => Or.inr ⟨h, Or.inl h'⟩
  have ak := mul_pos ha hk
  have aτ : 0 < a * τ := hk.trans t2
  have bτ : 0 < b * τ := one_pos.trans t1
  refine hasInwardMotion_of_lexView _ (pt 1 (τ • v)) (pt 0 (v.2, -v.1)) 0 (pt_ne_zero _) (k := 5) (by norm_num) r ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp [r]
  · intro i j hj hj'
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj')
    · refine L1 ((det_view _ _ _ _ _ _ _ _ _ _ _ _ _).trans (by ring)) ((mul_pos hv ?_).trans_eq (det_tilt _ _ _ _ _ _ _ _ _ _).symm); linarith
    · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
    · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
    · refine L1 ((det_view _ _ _ _ _ _ _ _ _ _ _ _ _).trans (by ring)) ((mul_pos hv ?_).trans_eq (det_tilt _ _ _ _ _ _ _ _ _ _).symm); linarith
    · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
    · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
    · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
    · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
    · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
    · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
    · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
    · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
    · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
    · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
    · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
  · intro y hy hne i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h | h | h | h
    · exact absurd h (hne 1)
    · -- `S` is under the side from `(-a, A)` to `(a, A)`
      rw [h]
      fin_cases i
      · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
      · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
      · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
      · refine L1 ((det_view _ _ _ _ _ _ _ _ _ _ _ _ _).trans (by ring)) ((mul_pos hv ?_).trans_eq (det_tilt _ _ _ _ _ _ _ _ _ _).symm); linarith
      · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
    · rw [h]
      have q1 := mul_pos k0 bτ
      have q2 := mul_pos (sub_pos.2 k1) aτ
      fin_cases i
      · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); nlinarith [mul_pos k0 (sub_pos.2 t1)]
      · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); nlinarith [mul_pos k0 (sub_pos.2 t1)]
      · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
      · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
      · refine L0 ((mul_pos hD ?_).trans_eq (det_view _ _ _ _ _ _ _ _ _ _ _ _ _).symm); linarith
    · exact absurd h (hne 0)
    · exact absurd h (hne 2)
    · exact absurd h (hne 4)
    · exact absurd h (hne 3)
  · -- the heights
    have T2 : LexPos3 (⟪r 2 - r 1, pt 1 (τ • v)⟫) (⟪r 2 - r 1, pt 0 (v.2, -v.1)⟫) (⟪r 2 - r 1, (0 : ℝ³)⟫) :=
      L0 (lt_of_lt_of_eq (by linarith) (inner_view T v s τ _ _ _ _ _ _).symm)
    have T3 : LexPos3 (⟪r 3 - r 2, pt 1 (τ • v)⟫) (⟪r 3 - r 2, pt 0 (v.2, -v.1)⟫) (⟪r 3 - r 2, (0 : ℝ³)⟫) :=
      L0 (lt_of_lt_of_eq (by linarith) (inner_view T v s τ _ _ _ _ _ _).symm)
    have T4 : LexPos3 (⟪r 4 - r 3, pt 1 (τ • v)⟫) (⟪r 4 - r 3, pt 0 (v.2, -v.1)⟫) (⟪r 4 - r 3, (0 : ℝ³)⟫) :=
      L0 (lt_of_lt_of_eq (by linarith) (inner_view T v s τ _ _ _ _ _ _).symm)
    rcases d2 with d2 | d2
    · have T5 : LexPos3 (⟪r 4 - r 0, pt 1 (τ • v)⟫) (⟪r 4 - r 0, pt 0 (v.2, -v.1)⟫) (⟪r 4 - r 0, (0 : ℝ³)⟫) :=
        L0 (lt_of_lt_of_eq (by linarith) (inner_view T v s τ _ _ _ _ _ _).symm)
      refine ⟨4, fun i hi => ?_⟩
      fin_cases i
      · exact Or.inl T5
      · exact Or.inr T2
      · exact Or.inr T3
      · exact Or.inr T4
      · exact absurd rfl hi
    · have T5 : LexPos3 (⟪r 0 - r 4, pt 1 (τ • v)⟫) (⟪r 0 - r 4, pt 0 (v.2, -v.1)⟫) (⟪r 0 - r 4, (0 : ℝ³)⟫) :=
        L0 (lt_of_lt_of_eq (by linarith) (inner_view T v s τ _ _ _ _ _ _).symm)
      refine ⟨0, fun i hi => ?_⟩
      fin_cases i
      · exact absurd rfl hi
      · exact Or.inr T2
      · exact Or.inr T3
      · exact Or.inr T4
      · exact Or.inr T5

/-- The same without coordinates: `A` is ahead of `B` in the direction of the parallel sides, or level with it and `a < b`. -/
theorem parallel_ahead (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hA : A - S = k • (B - T)) (hD : 0 < det2 (B - T) (S - T))
    (h0 : 0 < det2 (B - T) (R - T)) (h1 : det2 (B - T) (R - T) < det2 (B - T) (S - T))
    (hX : 0 < dot (B - T) (A - B) ∨ 0 = dot (B - T) (A - B) ∧ a < b) : IsLocallyRupert (mirrorSolid T S R B A b a) := by
  set v := B - T with hv
  set s := S - T with hs
  set D := det2 v s with hDd
  set κ := det2 v (R - T) / D with hκ
  set ρ := det2 (R - T) s / D with hρ
  have k0 : 0 < κ := div_pos h0 hD
  have k1 : κ < 1 := (div_lt_one hD).2 h1
  have eS : S = T + (0 : ℝ) • v + (1 : ℝ) • s := by rw [hs]; module
  have eB : B = T + (1 : ℝ) • v + (0 : ℝ) • s := by rw [hv]; module
  have eA : A = T + k • v + (1 : ℝ) • s := by rw [← hA, hs]; module
  have eR : R = T + ρ • v + κ • s := by
    have e1 : D * ρ = det2 (R - T) s := by rw [hρ]; field_simp
    have e2 : D * κ = det2 v (R - T) := by rw [hκ]; field_simp
    ext
    · refine mul_left_cancel₀ hD.ne' ?_
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have : D * (T.1 + ρ * v.1 + κ * s.1) = D * T.1 + (D * ρ) * v.1 + (D * κ) * s.1 := by ring
      rw [this, e1, e2, hDd]; simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
    · refine mul_left_cancel₀ hD.ne' ?_
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have : D * (T.2 + ρ * v.2 + κ * s.2) = D * T.2 + (D * ρ) * v.2 + (D * κ) * s.2 := by ring
      rw [this, e1, e2, hDd]; simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  have X : dot v (A - B) = (k - 1) * dot v v + dot v s := by
    rw [eA, eB]; simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have vv : 0 < dot v v := by
    have g : 0 ≤ dot v v := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    refine g.lt_of_ne fun h => hD.ne' ?_
    have z1 : v.1 = 0 := by simp only [dot] at h; nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]
    have z2 : v.2 = 0 := by simp only [dot] at h; nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]
    rw [hDd, det2, z1, z2]; ring
  have ev : ∀ {d : ℝ} (c : ℝ), 0 < d → ∀ᶠ τ : ℝ in Filter.atTop, c < d * τ := fun c hd =>
    (Filter.tendsto_id.const_mul_atTop hd).eventually_gt_atTop c
  have w : 0 < (1 - κ) * b + κ * a := add_pos (mul_pos (sub_pos.2 k1) hb) (mul_pos k0 ha)
  have dd : ∀ᶠ τ : ℝ in Filter.atTop, a - b < τ * ((k - 1) * dot v v + dot v s) ∧
      (b - a < τ * ((k - 1) * dot v v + dot v s) ∨ τ * ((k - 1) * dot v v + dot v s) < b - a) := by
    rw [X] at hX
    rcases hX with hX | ⟨hX, hab⟩
    · filter_upwards [ev (a - b) hX, ev (b - a) hX] with τ g1 g2
      exact ⟨by linarith, Or.inl (by linarith)⟩
    · refine Filter.Eventually.of_forall fun τ => ?_
      rw [← hX, mul_zero]
      exact ⟨by linarith, Or.inr (by linarith)⟩
  obtain ⟨τ, t1, t2, t3, r1, r2, d1, d2⟩ := ((ev 1 hb).and ((ev k ha).and ((ev b vv).and
    ((ev (ρ - (1 - κ) - κ * k) w).and ((ev ((1 - κ) + κ * k - ρ) w).and dd))))).exists
  have key := parallel_coords (T := T) (ρ := ρ) hD vv ha hb hk k0 k1 t1 t2 (by linarith) (by linarith) (by linarith) d1 d2
  rwa [← eS, ← eB, ← eA, ← eR] at key

theorem isLocallyRupert_of_refl (h : IsLocallyRupert (mirrorSolid (refl T) (refl S) (refl R) (refl B) (refl A) b a)) :
    IsLocallyRupert (mirrorSolid T S R B A b a) := by
  classical
  have := isLocallyRupert_image_isometry reflSpace (r := 1) one_ne_zero 0 h
  rw [image_reflSpace] at this
  simpa only [SliceMirror.refl, neg_neg, Prod.mk.eta] using this

theorem mirrorSolid_swap : mirrorSolid S T R A B a b = mirrorSolid T S R B A b a := by
  classical
  ext y; simp only [mirrorSolid, Finset.mem_insert, Finset.mem_singleton]; tauto

theorem det2_refl_sub (p q r t : ℝ × ℝ) : det2 (refl p - refl q) (refl r - refl t) = -det2 (p - q) (r - t) := by
  simp only [det2, SliceMirror.refl, Prod.fst_sub, Prod.snd_sub]; ring

/-- **Two parallel sides.** -/
theorem parallel (hP : Pentagon T B R A S) (ha : 0 < a) (hb : 0 < b) (h : det2 (B - T) (A - S) = 0) : IsLocallyRupert (mirrorSolid T S R B A b a) := by
  by_contra hN
  have hne := (chordWalls_of_mirrorSolid (T := T) (S := S) (R := R) (B := B) (A := A) ?_ hb.ne' ha.ne' hN).1
  swap
  · right
    have f : ∀ p q r, orient (refl p) (refl r) (refl q) = orient p q r := by
      intro p q r; rw [orient_refl]; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    have c : ∀ p q r : ℝ × ℝ, orient q r p = orient p q r := by
      intro p q r; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := hP
    constructor <;> first
      | (rw [f]; assumption)
      | (rw [f, c]; assumption)
      | (rw [f, c, c]; assumption)
  rw [abs_of_pos ha, abs_of_pos hb] at hne
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := hP
  set k := orient T A S / orient T B S with hk
  have k0 : 0 < k := div_pos h034 h014
  have ek : k * orient T B S = orient T A S := by rw [hk]; field_simp
  have hA : A - S = k • (B - T) := by
    ext
    · refine mul_left_cancel₀ h014.ne' ?_
      simp only [Prod.smul_fst, smul_eq_mul]
      have : orient T B S * (k * (B - T).1) = (k * orient T B S) * (B - T).1 := by ring
      rw [this, ek]; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at h ⊢; linear_combination (S.1 - T.1) * h
    · refine mul_left_cancel₀ h014.ne' ?_
      simp only [Prod.smul_snd, smul_eq_mul]
      have : orient T B S * (k * (B - T).2) = (k * orient T B S) * (B - T).2 := by ring
      rw [this, ek]; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at h ⊢; linear_combination (S.2 - T.2) * h
  have h1 : det2 (B - T) (R - T) < det2 (B - T) (S - T) := by
    have e : orient R A S = k * (det2 (B - T) (S - T) - det2 (B - T) (R - T)) := by
      have : orient R A S = det2 (A - S) (S - R) := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
      rw [this, hA]; simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e] at h234
    linarith [pos_of_mul_pos_right h234 k0.le]
  have fwd : ¬ (0 < dot (B - T) (A - B) ∨ 0 = dot (B - T) (A - B) ∧ a < b) := fun hX => hN (parallel_ahead ha hb k0 hA h014 h012 h1 hX)
  -- exchange `T`, `B` with `S`, `A`
  have bwd : ¬ (0 < dot (A - S) (B - A) ∨ 0 = dot (A - S) (B - A) ∧ b < a) := fun hX => by
    refine hN ?_
    rw [← mirrorSolid_swap]
    refine isLocallyRupert_of_refl (parallel_ahead (k := k⁻¹) hb ha (inv_pos.2 k0) ?_ ?_ ?_ ?_ ?_)
    · have e1 := congrArg Prod.fst hA
      have e2 := congrArg Prod.snd hA
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2
      ext <;> simp only [SliceMirror.refl, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · rw [e1]; field_simp
      · have : -A.2 - -S.2 = k * (-B.2 - -T.2) := by linarith
        rw [this]; field_simp
    · rw [det2_refl_sub]; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at h034 ⊢; linarith
    · rw [det2_refl_sub]; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at h234 ⊢; linarith
    · rw [det2_refl_sub, det2_refl_sub, hA]
      have := mul_pos k0 h012
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢; linarith
    · rwa [dot_refl_sub]
  have e : dot (A - S) (B - A) = -(k * dot (B - T) (A - B)) := by
    rw [hA]; simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [e] at bwd
  rcases lt_trichotomy 0 (dot (B - T) (A - B)) with g | g | g
  · exact fwd (Or.inl g)
  · rcases lt_or_gt_of_ne hne with g' | g'
    · exact fwd (Or.inr ⟨g, g'⟩)
    · exact bwd (Or.inr ⟨by rw [← g]; ring, g'⟩)
  · exact bwd (Or.inl (by linarith [mul_pos k0 (neg_pos.2 g)]))

/-- The conditions can be satisfied. -/
example : Pentagon (0, 0) (1, 0) (2, 1) (1, 2) (0, 2) ∧ det2 ((1, 0) - (0, 0)) ((1, 2) - (0, 2)) = 0 := by
  constructor
  · constructor <;> norm_num [orient, det2]
  · norm_num [det2]

example : Pentagon (0, 0) (1, 0) (2, 1) (1, 3) (0, 2) ∧ 0 < det2 ((1, 0) - (0, 0)) ((1, 3) - (0, 2)) := by
  constructor
  · constructor <;> norm_num [orient, det2]
  · norm_num [det2]

end MinimalityExtra.ParallelChords
