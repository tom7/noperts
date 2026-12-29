module

public import MinimalityExtra.AnEdgeAndOneMoreView
public import MinimalityExtra.LargeCoordinates

/-!
# A vertex that moves into the solid

A vertex `O` moves to a point `T` of the solid, and the other vertices `w` stay. The number of vertices is arbitrary.

- `Areas`, `valley`: `O` is a valley of a unimodal outline, and without `O` there is no new corner. Then `T` is a corner between the same neighbors, or it is hidden.
- `hidden`: `O` is hidden.
- `Turns`, `peak`: `O` is a peak, and without `O` there is one new corner. There are four possible outlines.
- `low`, `low_shape`, `low_P`, `unimodal_low`: `tipAndTwoTriangles p q` with a lower tip. The coordinates of the directions change by an affine map, so the view of `UnimodalQuadrilateralViewIsLocallyRupert` remains possible.
- `pair_low`, `three_low`: right angles at the old tip.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TipGoesDown

open LeverPentagon (S ccw_or S_neg locallyRupert_of_outline)
open EdgeRow (outline_of_sign exists_sign corner corner_injective)

section Moves

variable {n k : ℕ} {w : Fin n → ℝ³} {O T u : ℝ³} {c : Fin (k + 3) → Fin n} {s σ : ℝ}

/-- Twice the signed area of the shadow of a triangle, times the length of `u`. -/
noncomputable def D (u a b c : ℝ³) : ℝ := det3 (b - a) (c - a) u

/-- The solid with the vertices `O` and `w`. -/
def V (O : ℝ³) (w : Fin n → ℝ³) : Fin (n + 1) → ℝ³ := Fin.cons O w

/-- The outline with one more corner `0`. -/
def R (c : Fin (k + 3) → Fin n) : Fin (k + 4) → Fin (n + 1) := Fin.cons 0 (Fin.succ ∘ c)

theorem R_injective (hc : Function.Injective c) : Function.Injective (R c) := by
  rw [R, Fin.cons_injective_iff]
  exact ⟨fun ⟨i, hi⟩ => Fin.succ_ne_zero _ hi, (Fin.succ_injective _).comp hc⟩

/-! ## The cyclic order -/

theorem succ_add (i : Fin (k + 3)) (h : i ≠ Fin.last _) : i.succ + 1 = (i + 1).succ := by
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 h
  rw [Fin.coeSucc_eq_succ]
  exact Fin.coeSucc_eq_succ (a := j.succ)

theorem last_add : (Fin.last (k + 2)).succ + 1 = 0 := by rw [Fin.succ_last, Fin.last_add_one]

theorem succ_sub (i : Fin (k + 3)) (h : i ≠ 0) : i.succ - 1 = (i - 1).succ := by
  have : i - 1 ≠ Fin.last _ := fun e => h (by rw [← sub_add_cancel i 1, e, Fin.last_add_one])
  rw [sub_eq_iff_eq_add, succ_add _ this, sub_add_cancel]

theorem zero_sub' : (0 : Fin (k + 3)).succ - 1 = 0 := by rw [Fin.succ_zero_eq_one, sub_self]

/-! ## Areas -/

/-- A linear inequality for all vertices is true in the convex hull. -/
theorem hull_nonneg {a b y : ℝ³} (h : ∀ i, 0 ≤ σ * D u a b (V O w i)) (hy : y ∈ convexHull ℝ (Set.range (V O w))) : 0 ≤ σ * D u a b y := by
  have C : Convex ℝ {z | 0 ≤ σ * D u a b z} := by
    intro z hz z' hz' p q hp hq hpq
    have e : σ * D u a b (p • z + q • z') = p * (σ * D u a b z) + q * (σ * D u a b z') := by
      obtain rfl : p = 1 - q := by linarith
      simp only [D, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [Set.mem_ofPred_eq, e]
    exact add_nonneg (mul_nonneg hp hz) (mul_nonneg hq hz')
  exact convexHull_min (Set.range_subset_iff.2 h) C hy

theorem D_line (a b y : ℝ³) : σ * D u a b (O + s • (y - O)) = (1 - s) * (σ * D u a b O) + s * (σ * D u a b y) := by
  simp only [D, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem D_swap (a b c : ℝ³) : D u a b c = -D u b a c := by simp only [D, det3, PiLp.sub_apply]; ring
theorem D_cyc (a b c : ℝ³) : D u a b c = D u b c a := by simp only [D, det3, PiLp.sub_apply]; ring
theorem D_left (a b : ℝ³) : D u a b a = 0 := by simp only [D, det3, PiLp.sub_apply]; ring
theorem D_right (a b : ℝ³) : D u a b b = 0 := by simp only [D, det3, PiLp.sub_apply]; ring

/-- `T` is a point of the hull of `O` and `w`, with a positive weight at `O`. -/
def Inward (O : ℝ³) (w : Fin n → ℝ³) (T : ℝ³) : Prop := ∃ y ∈ convexHull ℝ (Set.range (V O w)), ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ T = O + s • (y - O)

theorem Inward.nonneg (hT : Inward O w T) {a b : ℝ³} (h : ∀ i, 0 ≤ σ * D u a b (V O w i)) : 0 ≤ σ * D u a b T := by
  obtain ⟨y, hy, s, s0, s1, rfl⟩ := hT
  rw [D_line]
  exact add_nonneg (mul_nonneg (by linarith) (h 0)) (mul_nonneg s0 (hull_nonneg h hy))

theorem Inward.pos (hT : Inward O w T) {a b : ℝ³} (h : ∀ i, 0 ≤ σ * D u a b (V O w i)) (h0 : 0 < σ * D u a b O) : 0 < σ * D u a b T := by
  obtain ⟨y, hy, s, s0, s1, rfl⟩ := hT
  rw [D_line]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h0) (mul_nonneg s0 (hull_nonneg h hy))

/-! ## The areas of an outline with and without the corner `O` -/

/-- The strict inequalities for the view `u`. The corners before and after `O` are `w (c (Fin.last _))` and `w (c 0)`. -/
structure Areas (w : Fin n → ℝ³) (O : ℝ³) (c : Fin (k + 3) → Fin n) (σ : ℝ) (u : ℝ³) : Prop where
  next : ∀ j, j ≠ c 0 → 0 < σ * D u O (w (c 0)) (w j)
  prev : ∀ j, j ≠ c (Fin.last _) → 0 < σ * D u (w (c (Fin.last _))) O (w j)
  side : ∀ (m : Fin (k + 2)) j, j ≠ c m.castSucc → j ≠ c m.succ → 0 < σ * D u (w (c m.castSucc)) (w (c m.succ)) (w j)
  sideO : ∀ m : Fin (k + 2), 0 < σ * D u (w (c m.castSucc)) (w (c m.succ)) O
  base : ∀ j, j ≠ c (Fin.last _) → j ≠ c 0 → 0 < σ * D u (w (c (Fin.last _))) (w (c 0)) (w j)

theorem last_ne : Fin.last (k + 2) ≠ 0 := Fin.last_pos.ne'

theorem areas (hc : Function.Injective c) (h1 : HasOutline w u c) (h2 : HasOutline (V O w) u (R c)) : ∃ σ, Areas w O c σ u := by
  obtain ⟨τ, h1⟩ := exists_sign (by omega) hc h1
  obtain ⟨σ, h2⟩ := exists_sign (by omega) (R_injective hc) h2
  have side : ∀ (m : Fin (k + 2)) j, j ≠ c m.castSucc → j ≠ c m.succ → 0 < σ * D u (w (c m.castSucc)) (w (c m.succ)) (w j) := fun m j j1 j2 => by
    have := h2 m.castSucc.succ j.succ
    rw [succ_add _ (Fin.castSucc_lt_last m).ne, Fin.coeSucc_eq_succ] at this
    exact this (fun e => j1 (Fin.succ_injective _ e)) (fun e => j2 (Fin.succ_injective _ e))
  refine ⟨σ, fun j j1 => ?_, fun j j1 => ?_, side, fun m => ?_, fun j j1 j2 => ?_⟩
  · have := h2 0 j.succ (Fin.succ_ne_zero _)
    rw [zero_add, ← Fin.succ_zero_eq_one] at this
    exact this fun e => j1 (Fin.succ_injective _ e)
  · have := h2 (Fin.last _).succ j.succ (fun e => j1 (Fin.succ_injective _ e))
    rw [last_add] at this
    exact this (Fin.succ_ne_zero _)
  · have := h2 m.castSucc.succ 0 (Fin.succ_ne_zero _).symm
    rw [succ_add _ (Fin.castSucc_lt_last m).ne, Fin.coeSucc_eq_succ] at this
    exact this (Fin.succ_ne_zero _).symm
  · -- compare the two orientations at the side after `c 0`
    have n1 : c (Fin.last _) ≠ c (0 : Fin (k + 2)).castSucc := hc.ne last_ne
    have n2 : c (Fin.last _) ≠ c (0 : Fin (k + 2)).succ := hc.ne fun e => by simp [Fin.ext_iff] at e
    have a1 := side 0 _ n1 n2
    have a2 := h1 (0 : Fin (k + 2)).castSucc _ n1 (by rw [Fin.coeSucc_eq_succ]; exact n2)
    rw [Fin.coeSucc_eq_succ] at a2
    have a3 := h1 (Fin.last _) j j1 (by rw [Fin.last_add_one]; exact j2)
    rw [Fin.last_add_one] at a3
    change 0 < τ * D u _ _ _ at a2 a3
    have : 0 < (τ * D u (w (c (0 : Fin (k + 2)).castSucc)) (w (c (0 : Fin (k + 2)).succ)) (w (c (Fin.last _)))) * (σ * D u (w (c (Fin.last _))) (w (c 0)) (w j)) := by
      have := mul_pos a1 a3
      linarith
    exact pos_of_mul_pos_right this a2.le

theorem Areas.nonneg_side (A : Areas w O c σ u) (m : Fin (k + 2)) (i : Fin (n + 1)) : 0 ≤ σ * D u (w (c m.castSucc)) (w (c m.succ)) (V O w i) := by
  induction i using Fin.cases with
  | zero => exact (A.sideO m).le
  | succ j =>
    change 0 ≤ σ * D u _ _ (w j)
    by_cases j1 : j = c m.castSucc
    · rw [j1, D_left, mul_zero]
    by_cases j2 : j = c m.succ
    · rw [j2, D_right, mul_zero]
    exact (A.side m j j1 j2).le

theorem Areas.nonneg_next (A : Areas w O c σ u) (i : Fin (n + 1)) : 0 ≤ σ * D u O (w (c 0)) (V O w i) := by
  induction i using Fin.cases with
  | zero => change 0 ≤ σ * D u _ _ O; rw [D_left, mul_zero]
  | succ j =>
    change 0 ≤ σ * D u _ _ (w j)
    by_cases j1 : j = c 0
    · rw [j1, D_right, mul_zero]
    exact (A.next j j1).le

theorem Areas.nonneg_prev (A : Areas w O c σ u) (i : Fin (n + 1)) : 0 ≤ σ * D u (w (c (Fin.last _))) O (V O w i) := by
  induction i using Fin.cases with
  | zero => change 0 ≤ σ * D u _ _ O; rw [D_right, mul_zero]
  | succ j =>
    change 0 ≤ σ * D u _ _ (w j)
    by_cases j1 : j = c (Fin.last _)
    · rw [j1, D_left, mul_zero]
    exact (A.prev j j1).le

theorem Areas.u_ne (A : Areas w O c σ u) : u ≠ 0 := by
  rintro rfl
  have := A.sideO 0
  simp [D, det3] at this

theorem pluecker (O b a T z : ℝ³) : D u O b a * D u T b z = D u O b z * D u T b a + D u O b T * D u a b z := by
  simp only [D, det3, PiLp.sub_apply]; ring

theorem pluecker' (O b a T z : ℝ³) : D u a O b * D u a T z = D u a O z * D u a T b + D u a O T * D u a b z := by
  simp only [D, det3, PiLp.sub_apply]; ring

/-- `T` is a corner between the same two neighbors. -/
theorem Areas.outline_corner (A : Areas w O c σ u) (hc : Function.Injective c) (hT : Inward O w T) (h : σ * D u (w (c (Fin.last _))) (w (c 0)) T < 0) : HasOutline (V T w) u (R c) := by
  have n0 : c (Fin.last _) ≠ c 0 := hc.ne last_ne
  refine outline_of_sign (σ := σ) A.u_ne fun i j j1 j2 => ?_
  induction i using Fin.cases with
  | zero =>
    rw [zero_add, ← Fin.succ_zero_eq_one] at j2 ⊢
    induction j using Fin.cases with
    | zero => exact absurd rfl j1
    | succ j =>
      change 0 < σ * D u T (w (c 0)) (w j)
      have j3 : j ≠ c 0 := fun e => j2 (by rw [e]; rfl)
      have t1 : 0 < σ * D u T (w (c 0)) (w (c (Fin.last _))) := by rw [D_cyc, D_swap]; linarith [D_cyc (u := u) (w (c (Fin.last _))) (w (c 0)) T]
      by_cases j4 : j = c (Fin.last _)
      · rw [j4]; exact t1
      have a := A.next _ n0
      refine pos_of_mul_pos_right (a := σ * D u O (w (c 0)) (w (c (Fin.last _)))) ?_ a.le
      have := mul_pos (A.next j j3) t1
      have := mul_nonneg (hT.nonneg A.nonneg_next) (A.base j j4 j3).le
      linear_combination (exp := 1) this + mul_pos (A.next j j3) t1 - σ * σ * pluecker (u := u) O (w (c 0)) (w (c (Fin.last _))) T (w j)
  | succ i =>
    by_cases hi : i = Fin.last _
    · subst hi
      rw [last_add] at j2 ⊢
      induction j using Fin.cases with
      | zero => exact absurd rfl j2
      | succ j =>
        change 0 < σ * D u (w (c (Fin.last _))) T (w j)
        have j3 : j ≠ c (Fin.last _) := fun e => j1 (by rw [e]; rfl)
        have t1 : 0 < σ * D u (w (c (Fin.last _))) T (w (c 0)) := by
          have e : D u (w (c (Fin.last _))) T (w (c 0)) = -D u (w (c (Fin.last _))) (w (c 0)) T := by simp only [D, det3, PiLp.sub_apply]; ring
          rw [e]; linarith
        by_cases j4 : j = c 0
        · rw [j4]; exact t1
        have a := A.prev _ n0.symm
        refine pos_of_mul_pos_right (a := σ * D u (w (c (Fin.last _))) O (w (c 0))) ?_ a.le
        have := mul_nonneg (hT.nonneg A.nonneg_prev) (A.base j j3 j4).le
        linear_combination (exp := 1) this + mul_pos (A.prev j j3) t1 - σ * σ * pluecker' (u := u) O (w (c 0)) (w (c (Fin.last _))) T (w j)
    · obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      rw [succ_add _ hi, Fin.coeSucc_eq_succ] at j2 ⊢
      induction j using Fin.cases with
      | zero => exact hT.pos (A.nonneg_side m) (A.sideO m)
      | succ j => exact A.side m j (fun e => j1 (by rw [e]; rfl)) fun e => j2 (by rw [e]; rfl)

/-- `T` is hidden behind the side between the two neighbors. -/
theorem Areas.outline_hidden (A : Areas w O c σ u) (hT : Inward O w T) (h : 0 < σ * D u (w (c (Fin.last _))) (w (c 0)) T) : HasOutline (V T w) u (Fin.succ ∘ c) := by
  refine outline_of_sign (σ := σ) A.u_ne fun i j j1 j2 => ?_
  by_cases hi : i = Fin.last _
  · subst hi
    rw [Fin.last_add_one] at j2 ⊢
    induction j using Fin.cases with
    | zero => exact h
    | succ j => exact A.base j (fun e => j1 (by rw [e]; rfl)) fun e => j2 (by rw [e]; rfl)
  · obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    rw [Fin.coeSucc_eq_succ] at j2 ⊢
    induction j using Fin.cases with
    | zero => exact hT.pos (A.nonneg_side m) (A.sideO m)
    | succ j => exact A.side m j (fun e => j1 (by rw [e]; rfl)) fun e => j2 (by rw [e]; rfl)

/-! ## Heights -/

/-- Unimodal: only the two neighboring corners `p` and `p + 1` can be peaks. -/
def UnimodalHeights {m k : ℕ} (x : Fin m → ℝ³) (u : ℝ³) (r : Fin (k + 1) → Fin m) (p : Fin (k + 1)) : Prop :=
  ∀ i, i ≠ p → i ≠ p + 1 → ⟪x (r i), u⟫ < ⟪x (r (i - 1)), u⟫ ∨ ⟪x (r i), u⟫ < ⟪x (r (i + 1)), u⟫

/-- `O` is a valley of a unimodal outline, and `T` is lower than one of the neighbors. -/
structure Heights (w : Fin n → ℝ³) (O T : ℝ³) (c : Fin (k + 3) → Fin n) (p : Fin (k + 4)) (u : ℝ³) : Prop where
  unimodal : UnimodalHeights (V O w) u (R c) p
  next : ⟪O, u⟫ < ⟪w (c 0), u⟫
  prev : ⟪O, u⟫ < ⟪w (c (Fin.last _)), u⟫
  low : ⟪T, u⟫ < ⟪w (c (Fin.last _)), u⟫ ∨ ⟪T, u⟫ < ⟪w (c 0), u⟫

/-- The corners of `w`: each one that was not a peak is lower than a neighbor that is not `O`. -/
theorem Heights.corner {p : Fin (k + 4)} (H : Heights w O T c p u) (i : Fin (k + 3)) (h1 : i.succ ≠ p) (h2 : i.succ ≠ p + 1) :
    (i ≠ 0 ∧ ⟪w (c i), u⟫ < ⟪w (c (i - 1)), u⟫) ∨ (i ≠ Fin.last _ ∧ ⟪w (c i), u⟫ < ⟪w (c (i + 1)), u⟫) := by
  rcases H.unimodal _ h1 h2 with h | h
  · by_cases hi : i = 0
    · subst hi; rw [zero_sub'] at h; exact absurd h H.next.not_gt
    · rw [succ_sub _ hi] at h; exact .inl ⟨hi, h⟩
  · by_cases hi : i = Fin.last _
    · subst hi; rw [last_add] at h; exact absurd h H.prev.not_gt
    · rw [succ_add _ hi] at h; exact .inr ⟨hi, h⟩

theorem Heights.unimodal_corner {p : Fin (k + 4)} (H : Heights w O T c p u) : UnimodalHeights (V T w) u (R c) p := by
  intro i h1 h2
  induction i using Fin.cases with
  | zero =>
    have e : (0 : Fin (k + 4)) - 1 = (Fin.last _).succ := by rw [sub_eq_iff_eq_add, last_add]
    rw [e, zero_add, ← Fin.succ_zero_eq_one]
    exact H.low
  | succ i =>
    rcases H.corner i h1 h2 with ⟨hi, h⟩ | ⟨hi, h⟩
    · rw [succ_sub _ hi]; exact .inl h
    · rw [succ_add _ hi]; exact .inr h

theorem Heights.unimodal_hidden {p : Fin (k + 4)} (H : Heights w O T c p u) : ∃ p', UnimodalHeights w u c p' := by
  have key : ∀ p' : Fin (k + 3), (∀ i, i ≠ p' → i ≠ p' + 1 → i.succ ≠ p ∧ i.succ ≠ p + 1) → ∃ p', UnimodalHeights w u c p' := fun p' h =>
    ⟨p', fun i i1 i2 => (H.corner i (h i i1 i2).1 (h i i1 i2).2).imp (·.2) (·.2)⟩
  induction p using Fin.cases with
  | zero =>
    refine key (Fin.last _) fun i i1 i2 => ⟨Fin.succ_ne_zero _, ?_⟩
    rw [Fin.last_add_one] at i2
    rw [zero_add, ← Fin.succ_zero_eq_one]
    exact fun e => i2 (Fin.succ_injective _ e)
  | succ p =>
    by_cases hp : p = Fin.last _
    · refine key (Fin.last _) fun i i1 i2 => ⟨fun e => i1 (hp ▸ Fin.succ_injective _ e), ?_⟩
      rw [hp, last_add]; exact Fin.succ_ne_zero _
    · refine key p fun i i1 i2 => ⟨fun e => i1 (Fin.succ_injective _ e), ?_⟩
      rw [succ_add _ hp]; exact fun e => i2 (Fin.succ_injective _ e)

/-! ## The valley -/

/-- The case that `T` does not project to the line of the two neighbors. -/
theorem valley_generic {p : Fin (k + 4)} (hc : Function.Injective c) (A : Areas w O c σ u) (H : Heights w O T c p u) (hT : Inward O w T) (h : D u (w (c (Fin.last _))) (w (c 0)) T ≠ 0) :
    IsLocallyRupert (univ.image (V T w)) := by
  have σ0 : σ ≠ 0 := by rintro rfl; have := A.sideO 0; simp at this
  rcases lt_or_gt_of_ne (mul_ne_zero σ0 h) with h | h
  · exact locallyRupert_of_outline (by omega) (R_injective hc) (A.outline_corner hc hT h) p H.unimodal_corner
  · obtain ⟨p', hp⟩ := H.unimodal_hidden
    exact locallyRupert_of_outline (by omega) ((Fin.succ_injective _).comp hc) (A.outline_hidden hT h) p' hp

theorem near_D (a b z : ℝ³) (h : 0 < σ * D u a b z) : ∀ᶠ v in 𝓝 u, 0 < σ * D v a b z := by
  have c : Continuous fun v : ℝ³ => σ * D v a b z := by unfold D det3; fun_prop
  exact (c.tendsto u).eventually (lt_mem_nhds h)

theorem near_lt (a b : ℝ³) (h : ⟪a, u⟫ < ⟪b, u⟫) : ∀ᶠ v in 𝓝 u, ⟪a, v⟫ < ⟪b, v⟫ :=
  ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h

theorem Areas.near (A : Areas w O c σ u) : ∀ᶠ v in 𝓝 u, Areas w O c σ v := by
  filter_upwards [eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h => near_D _ _ _ (A.next j h),
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h => near_D _ _ _ (A.prev j h),
    eventually_all.2 fun m => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' => near_D _ _ _ (A.side m j h h'),
    eventually_all.2 fun m => near_D _ _ _ (A.sideO m),
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' => near_D _ _ _ (A.base j h h')] with v h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

theorem Heights.near {p : Fin (k + 4)} (H : Heights w O T c p u) : ∀ᶠ v in 𝓝 u, Heights w O T c p v := by
  have or : ∀ {a b a' b' : ℝ³}, (⟪a, u⟫ < ⟪b, u⟫ ∨ ⟪a', u⟫ < ⟪b', u⟫) → ∀ᶠ v in 𝓝 u, ⟪a, v⟫ < ⟪b, v⟫ ∨ ⟪a', v⟫ < ⟪b', v⟫ := fun h =>
    h.elim (fun h => (near_lt _ _ h).mono fun _ => .inl) fun h => (near_lt _ _ h).mono fun _ => .inr
  filter_upwards [eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' => or (H.unimodal i h h'), near_lt _ _ H.next, near_lt _ _ H.prev, or H.low] with v h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Some view next to `u` is not in the plane of `a`, `b`, `z`. -/
theorem exists_apart {a b z : ℝ³} (h : cross (b - a) (z - a) ≠ 0) {P : ℝ³ → Prop} (hP : ∀ᶠ v in 𝓝 u, P v) : ∃ v, P v ∧ D v a b z ≠ 0 := by
  by_cases h0 : D u a b z = 0
  · obtain ⟨m, hm⟩ : ∃ m, m = cross (b - a) (z - a) := ⟨_, rfl⟩
    have e : ∀ t : ℝ, D (u + t • m) a b z = t * ⟪m, m⟫ := fun t => by
      have : D (u + t • m) a b z = D u a b z + t * D m a b z := by simp only [D, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, h0, zero_add]; congr 1
      have ic : ∀ a b c : ℝ³, det3 a b c = ⟪cross a b, c⟫ := fun a b c => by simp [cross, det3, PiLp.inner_apply, Fin.sum_univ_three]; ring
      rw [D, ic, ← hm]
    have lim : Tendsto (fun t : ℝ => u + t • m) (𝓝[>] 0) (𝓝 u) := by
      have : Continuous fun t : ℝ => u + t • m := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, h1, h2⟩ := ((lim.eventually hP).and self_mem_nhdsWithin).exists
    refine ⟨_, h1, ?_⟩
    rw [e]
    exact (mul_pos h2 (real_inner_self_pos.2 (hm ▸ h))).ne'
  · exact ⟨u, hP.self_of_nhds, h0⟩

theorem exists_line {a b z : ℝ³} (hab : a ≠ b) (h : cross (b - a) (z - a) = 0) : ∃ t : ℝ, z = a + t • (b - a) := by
  have h0 : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  obtain ⟨d, hd⟩ : ∃ d, d = b - a := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = z - a := ⟨_, rfl⟩
  rw [← hd, ← he] at h
  rw [← hd] at h0
  have q := real_inner_self_pos.2 h0
  have c0 : d 1 * e 2 - d 2 * e 1 = 0 := by simpa [cross] using congrFun (congrArg WithLp.ofLp h) 0
  have c1 : d 2 * e 0 - d 0 * e 2 = 0 := by simpa [cross] using congrFun (congrArg WithLp.ofLp h) 1
  have c2 : d 0 * e 1 - d 1 * e 0 = 0 := by simpa [cross] using congrFun (congrArg WithLp.ofLp h) 2
  have k : ⟪d, d⟫ • e = ⟪d, e⟫ • d := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    fin_cases i
    · change _ * e 0 = _ * d 0; linear_combination d 2 * c1 - d 1 * c2
    · change _ * e 1 = _ * d 1; linear_combination d 0 * c2 - d 2 * c0
    · change _ * e 2 = _ * d 2; linear_combination d 1 * c0 - d 0 * c1
  refine ⟨⟪d, d⟫⁻¹ * ⟪d, e⟫, ?_⟩
  rw [← hd, mul_smul, ← k, inv_smul_smul₀ q.ne', he]; abel

theorem hull_eq (h : T ∈ convexHull ℝ (Set.range w)) (hw : IsLocallyRupert (univ.image w)) : IsLocallyRupert (univ.image (V T w)) := by
  have e : convexHull ℝ ((univ.image (V T w) : Finset ℝ³) : Set ℝ³) = convexHull ℝ ((univ.image w : Finset ℝ³) : Set ℝ³) := by
    simp only [coe_image, coe_univ, Set.image_univ]
    refine subset_antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)
    · rintro _ ⟨i, rfl⟩
      induction i using Fin.cases with
      | zero => exact h
      | succ j => exact subset_convexHull ℝ _ ⟨j, rfl⟩
    · rintro _ ⟨j, rfl⟩; exact ⟨j.succ, rfl⟩
  unfold IsLocallyRupert at hw ⊢
  rwa [e]

theorem Areas.outline_w (A : Areas w O c σ u) : HasOutline w u c := by
  refine outline_of_sign (σ := σ) A.u_ne fun i j j1 j2 => ?_
  by_cases hi : i = Fin.last _
  · subst hi
    rw [Fin.last_add_one] at j2 ⊢
    exact A.base j j1 j2
  · obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    rw [Fin.coeSucc_eq_succ] at j2 ⊢
    exact A.side m j j1 j2

theorem valley {p : Fin (k + 4)} (hc : Function.Injective c) (A : Areas w O c σ u) (H : Heights w O T c p u) (hT : Inward O w T) : IsLocallyRupert (univ.image (V T w)) := by
  by_cases h : cross (w (c 0) - w (c (Fin.last _))) (T - w (c (Fin.last _))) = 0
  · -- `T` is on the line of the two neighbors, so it is between them
    have ab : w (c (Fin.last _)) ≠ w (c 0) := fun e => by
      have := A.next _ (hc.ne last_ne)
      rw [e, D_right, mul_zero] at this
      exact lt_irrefl _ this
    obtain ⟨t, ht⟩ := exists_line ab h
    have n1 : c 0 ≠ c (Fin.last (k + 1)).castSucc := hc.ne fun e => by simp [Fin.ext_iff] at e
    have n2 : c (Fin.last _) ≠ c (0 : Fin (k + 2)).succ := hc.ne fun e => by simp [Fin.ext_iff] at e
    have a1 := A.side (Fin.last _) _ n1 (hc.ne last_ne.symm)
    have a2 := A.side 0 _ (hc.ne last_ne) n2
    have b1 := hT.nonneg (A.nonneg_side (Fin.last _))
    have b2 := hT.nonneg (A.nonneg_side 0)
    have t0 : 0 ≤ t := by
      refine nonneg_of_mul_nonneg_left (b := σ * D u (w (c (Fin.last (k + 1)).castSucc)) (w (c (Fin.last (k + 1)).succ)) (w (c 0))) ?_ a1
      refine b1.trans_eq ?_
      rw [ht, Fin.succ_last]
      simp only [D, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have t1 : 0 ≤ 1 - t := by
      refine nonneg_of_mul_nonneg_left (b := σ * D u (w (c (0 : Fin (k + 2)).castSucc)) (w (c (0 : Fin (k + 2)).succ)) (w (c (Fin.last _)))) ?_ a2
      refine b2.trans_eq ?_
      rw [ht, Fin.castSucc_zero]
      simp only [D, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    obtain ⟨p', hp⟩ := H.unimodal_hidden
    refine hull_eq ?_ (locallyRupert_of_outline (by omega) hc A.outline_w p' hp)
    have h1 : w (c (Fin.last _)) ∈ convexHull ℝ (Set.range w) := subset_convexHull ℝ _ (Set.mem_range_self _)
    have h2 : w (c 0) ∈ convexHull ℝ (Set.range w) := subset_convexHull ℝ _ (Set.mem_range_self _)
    have e : T = (1 - t) • w (c (Fin.last _)) + t • w (c 0) := by rw [ht]; module
    rw [e]; exact convex_convexHull ℝ _ h1 h2 t1 t0 (by ring)
  · obtain ⟨v, ⟨A', H'⟩, h'⟩ := exists_apart h (A.near.and H.near)
    exact valley_generic hc A' H' hT h'

/-- `O` is hidden. -/
theorem hidden (hc : Function.Injective c) (h : HasOutline (V O w) u (Fin.succ ∘ c)) {p : Fin (k + 3)} (hp : UnimodalHeights w u c p) (hT : Inward O w T) : IsLocallyRupert (univ.image (V T w)) := by
  obtain ⟨σ, hσ⟩ := exists_sign (by omega) ((Fin.succ_injective _).comp hc) h
  refine locallyRupert_of_outline (by omega) ((Fin.succ_injective _).comp hc) (outline_of_sign (σ := σ) h.1 fun i j j1 j2 => ?_) p hp
  induction j using Fin.cases with
  | zero =>
    refine hT.pos (fun l => ?_) (hσ i 0 (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm)
    change 0 ≤ σ * D u (w (c i)) (w (c (i + 1))) _
    by_cases l1 : l = (Fin.succ ∘ c) i
    · rw [l1]; change 0 ≤ σ * D u _ _ (w (c i)); rw [D_left, mul_zero]
    by_cases l2 : l = (Fin.succ ∘ c) (i + 1)
    · rw [l2]; change 0 ≤ σ * D u _ _ (w (c (i + 1))); rw [D_right, mul_zero]
    exact (hσ i l l1 l2).le
  | succ j => exact hσ i j.succ j1 j2

/-! ## A peak, and one new corner -/

/-- An outline with the new corner `T` between the last corner and the first one. -/
theorem outline_insert (hu : u ≠ 0) (W : ∀ i j, j ≠ c i → j ≠ c (i + 1) → 0 < σ * D u (w (c i)) (w (c (i + 1))) (w j)) (ha : ∀ j, j ≠ c (Fin.last _) → 0 < σ * D u (w (c (Fin.last _))) T (w j))
    (hb : ∀ j, j ≠ c 0 → 0 < σ * D u T (w (c 0)) (w j)) (hT : ∀ i, i ≠ Fin.last _ → 0 < σ * D u (w (c i)) (w (c (i + 1))) T) : HasOutline (V T w) u (R c) := by
  refine outline_of_sign (σ := σ) hu fun i j j1 j2 => ?_
  induction i using Fin.cases with
  | zero =>
    rw [zero_add, ← Fin.succ_zero_eq_one] at j2 ⊢
    induction j using Fin.cases with
    | zero => exact absurd rfl j1
    | succ j => exact hb j fun e => j2 (by rw [e]; rfl)
  | succ i =>
    by_cases hi : i = Fin.last _
    · subst hi
      rw [last_add] at j2 ⊢
      induction j using Fin.cases with
      | zero => exact absurd rfl j2
      | succ j => exact ha j fun e => j1 (by rw [e]; rfl)
    · rw [succ_add _ hi] at j2 ⊢
      induction j using Fin.cases with
      | zero => exact hT i hi
      | succ j => exact W i j (fun e => j1 (by rw [e]; rfl)) fun e => j2 (by rw [e]; rfl)

/-- The strict inequalities for the view `u`. Without `O`, the outline is `c`. With `O`, the corner `c 0` is replaced by `O`. -/
structure Turns (w : Fin n → ℝ³) (O : ℝ³) (c : Fin (k + 3) → Fin n) (σ : ℝ) (u : ℝ³) : Prop where
  all : ∀ i j, j ≠ c i → j ≠ c (i + 1) → 0 < σ * D u (w (c i)) (w (c (i + 1))) (w j)
  prev : ∀ j, j ≠ c (Fin.last _) → 0 < σ * D u (w (c (Fin.last _))) O (w j)
  next : ∀ j, j ≠ c 1 → 0 < σ * D u O (w (c 1)) (w j)
  tip : ∀ i, i ≠ 0 → i ≠ Fin.last _ → 0 < σ * D u (w (c i)) (w (c (i + 1))) O

theorem one_ne : (1 : Fin (k + 3)) ≠ 0 := by simp
theorem one_ne_last : (1 : Fin (k + 3)) ≠ Fin.last _ := by simp [Fin.ext_iff]
theorem add_ne {i : Fin (k + 3)} (h : i ≠ Fin.last _) : i + 1 ≠ 0 := fun e => h (add_right_cancel (e.trans (Fin.last_add_one _).symm))
theorem two_ne : (1 + 1 : Fin (k + 3)) ≠ 0 := add_ne one_ne_last

theorem corner_zero (b : Fin (n + 1)) : corner c b 0 = b := ite_eq_left rfl
theorem corner_ne (b : Fin (n + 1)) {i : Fin (k + 3)} (h : i ≠ 0) : corner c b i = (c i).succ := ite_eq_right h

theorem turns (hc : Function.Injective c) (h1 : HasOutline w u c) (h2 : HasOutline (V O w) u (corner c 0)) : ∃ σ, Turns w O c σ u := by
  obtain ⟨τ, h1⟩ := exists_sign (by omega) hc h1
  obtain ⟨σ, h2⟩ := exists_sign (by omega) (corner_injective hc (.inl rfl)) h2
  have old : ∀ i, i ≠ 0 → i ≠ Fin.last _ → ∀ j, j ≠ c i → j ≠ c (i + 1) → 0 < σ * D u (w (c i)) (w (c (i + 1))) (w j) := fun i i0 i1 j j1 j2 => by
    have := h2 i j.succ
    rw [corner_ne _ i0, corner_ne _ (add_ne i1)] at this
    exact this (fun e => j1 (Fin.succ_injective _ e)) (fun e => j2 (Fin.succ_injective _ e))
  refine ⟨σ, fun i j j1 j2 => ?_, fun j j1 => ?_, fun j j1 => ?_, fun i i0 i1 => ?_⟩
  · have a1 := old 1 one_ne one_ne_last (c 0) (hc.ne one_ne.symm) (hc.ne two_ne.symm)
    have a2 := h1 1 (c 0) (hc.ne one_ne.symm) (hc.ne two_ne.symm)
    have a3 := h1 i j j1 j2
    change 0 < τ * D u _ _ _ at a2 a3
    refine pos_of_mul_pos_right (a := τ * D u (w (c 1)) (w (c (1 + 1))) (w (c 0))) ?_ a2.le
    have := mul_pos a1 a3
    linarith
  · have := h2 (Fin.last _) j.succ
    rw [Fin.last_add_one, corner_zero, corner_ne _ last_ne] at this
    exact this (fun e => j1 (Fin.succ_injective _ e)) (Fin.succ_ne_zero _)
  · have := h2 0 j.succ
    rw [zero_add, corner_zero, corner_ne _ one_ne] at this
    exact this (Fin.succ_ne_zero _) (fun e => j1 (Fin.succ_injective _ e))
  · have := h2 i 0
    rw [corner_ne _ i0, corner_ne _ (add_ne i1)] at this
    exact this (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm

/-- A linear inequality that is true for `O` and for all points of `w`. -/
theorem nonneg_all {a b : ℝ³} (h0 : 0 ≤ σ * D u a b O) (h : ∀ j, w j ≠ a → w j ≠ b → 0 ≤ σ * D u a b (w j)) (i : Fin (n + 1)) : 0 ≤ σ * D u a b (V O w i) := by
  induction i using Fin.cases with
  | zero => exact h0
  | succ j =>
    change 0 ≤ σ * D u a b (w j)
    by_cases j1 : w j = a
    · rw [j1, D_left, mul_zero]
    by_cases j2 : w j = b
    · rw [j2, D_right, mul_zero]
    exact h j j1 j2

theorem Turns.tip_pos (A : Turns w O c σ u) (hT : Inward O w T) (i : Fin (k + 3)) (i0 : i ≠ 0) (i1 : i ≠ Fin.last _) : 0 < σ * D u (w (c i)) (w (c (i + 1))) T :=
  hT.pos (nonneg_all (A.tip i i0 i1).le fun j j1 j2 => (A.all i j (fun e => j1 (by rw [e])) fun e => j2 (by rw [e])).le) (A.tip i i0 i1)

theorem Turns.prev_nonneg (A : Turns w O c σ u) (hT : Inward O w T) : 0 ≤ σ * D u (w (c (Fin.last _))) O T :=
  hT.nonneg (nonneg_all (by rw [D_right, mul_zero]) fun j j1 _ => (A.prev j fun e => j1 (by rw [e])).le)

theorem Turns.next_nonneg (A : Turns w O c σ u) (hT : Inward O w T) : 0 ≤ σ * D u O (w (c 1)) T :=
  hT.nonneg (nonneg_all (by rw [D_left, mul_zero]) fun j _ j2 => (A.next j fun e => j2 (by rw [e])).le)

/-- `T` is outside the side from the last corner to the first one. -/
theorem Turns.from_last (A : Turns w O c σ u) (hc : Function.Injective c) (hT : Inward O w T) (h : σ * D u (w (c (Fin.last _))) (w (c 0)) T < 0) (j : Fin n) (hj : j ≠ c (Fin.last _)) :
    0 < σ * D u (w (c (Fin.last _))) T (w j) := by
  have t1 : 0 < σ * D u (w (c (Fin.last _))) T (w (c 0)) := by
    have e : D u (w (c (Fin.last _))) T (w (c 0)) = -D u (w (c (Fin.last _))) (w (c 0)) T := by simp only [D, det3, PiLp.sub_apply]; ring
    rw [e]; linarith
  by_cases j4 : j = c 0
  · rw [j4]; exact t1
  refine pos_of_mul_pos_right (a := σ * D u (w (c (Fin.last _))) O (w (c 0))) ?_ (A.prev _ (hc.ne last_ne.symm)).le
  have b := A.all (Fin.last _) j hj (by rw [Fin.last_add_one]; exact j4)
  rw [Fin.last_add_one] at b
  have := mul_nonneg (A.prev_nonneg hT) b.le
  linear_combination (exp := 1) this + mul_pos (A.prev j hj) t1 - σ * σ * pluecker' (u := u) O (w (c 0)) (w (c (Fin.last _))) T (w j)

/-- `T` is outside the side from the first corner to the next one. -/
theorem Turns.to_next (A : Turns w O c σ u) (hc : Function.Injective c) (hT : Inward O w T) (h : σ * D u (w (c 0)) (w (c 1)) T < 0) (j : Fin n) (hj : j ≠ c 1) :
    0 < σ * D u T (w (c 1)) (w j) := by
  have t1 : 0 < σ * D u T (w (c 1)) (w (c 0)) := by
    have e : D u T (w (c 1)) (w (c 0)) = -D u (w (c 0)) (w (c 1)) T := by simp only [D, det3, PiLp.sub_apply]; ring
    rw [e]; linarith
  by_cases j4 : j = c 0
  · rw [j4]; exact t1
  refine pos_of_mul_pos_right (a := σ * D u O (w (c 1)) (w (c 0))) ?_ (A.next _ (hc.ne one_ne.symm)).le
  have b := A.all 0 j j4 (by rw [zero_add]; exact hj)
  rw [zero_add] at b
  have := mul_nonneg (A.next_nonneg hT) b.le
  linear_combination (exp := 1) this + mul_pos (A.next j hj) t1 - σ * σ * pluecker (u := u) O (w (c 1)) (w (c 0)) T (w j)

/-- `T` is outside the side from `a` to `B` and inside the side from `B` to `b`. Then all other points are on one side of the line of `T` and `B`. -/
theorem wedge {a b B z : ℝ³} (h1 : 0 < σ * D u B b a) (h2 : 0 < σ * D u B b T) (h3 : 0 < σ * D u B a T) (h4 : 0 ≤ σ * D u B b z) (h5 : 0 < σ * D u B z a) : 0 < σ * D u B z T := by
  refine pos_of_mul_pos_right (a := σ * D u B b a) ?_ h1.le
  have e : D u B b a * D u B z T = D u B b z * D u B a T + D u B b T * D u B z a := by simp only [D, det3, PiLp.sub_apply]; ring
  linear_combination (exp := 1) mul_nonneg h4 h3.le + mul_pos h2 h5 - σ * σ * e

/-- `T` is outside the side from `B` to `b` and inside the side from `a` to `B`. -/
theorem wedge' {a b B z : ℝ³} (h1 : 0 < σ * D u B b a) (h2 : 0 < σ * D u B T a) (h3 : 0 < σ * D u B T b) (h4 : 0 < σ * D u B b z) (h5 : 0 ≤ σ * D u B z a) : 0 < σ * D u B T z := by
  refine pos_of_mul_pos_right (a := σ * D u B b a) ?_ h1.le
  have e : D u B b a * D u B T z = D u B T a * D u B b z + D u B T b * D u B z a := by simp only [D, det3, PiLp.sub_apply]; ring
  linear_combination (exp := 1) mul_pos h2 h4 + mul_nonneg h3.le h5 - σ * σ * e

/-- The heights: `T` and the new corner are higher than the two neighbors of `O`, and no other corner is a peak. -/
structure Tops (w : Fin n → ℝ³) (O T : ℝ³) (c : Fin (k + 3) → Fin n) (u : ℝ³) : Prop where
  other : ∀ i, i ≠ 0 → ⟪V O w (corner c 0 i), u⟫ < ⟪V O w (corner c 0 (i - 1)), u⟫ ∨ ⟪V O w (corner c 0 i), u⟫ < ⟪V O w (corner c 0 (i + 1)), u⟫
  t1 : ⟪w (c 1), u⟫ < ⟪T, u⟫
  t2 : ⟪w (c (Fin.last _)), u⟫ < ⟪T, u⟫
  b1 : ⟪w (c 1), u⟫ < ⟪w (c 0), u⟫
  b2 : ⟪w (c (Fin.last _)), u⟫ < ⟪w (c 0), u⟫

/-- Each other corner has a higher neighbor that is not `O`, or it is one of the two neighbors of `O`. -/
theorem Tops.corners (H : Tops w O T c u) (i : Fin (k + 3)) (i0 : i ≠ 0) :
    i = 1 ∨ i = Fin.last _ ∨ (i ≠ 1 ∧ ⟪w (c i), u⟫ < ⟪w (c (i - 1)), u⟫) ∨ (i ≠ Fin.last _ ∧ ⟪w (c i), u⟫ < ⟪w (c (i + 1)), u⟫) := by
  by_cases i1 : i = 1
  · exact .inl i1
  by_cases i2 : i = Fin.last _
  · exact .inr (.inl i2)
  have := H.other i i0
  rw [corner_ne _ i0, corner_ne _ (sub_ne_zero.2 i1), corner_ne _ (add_ne i2)] at this
  exact .inr (.inr (this.imp (fun h => ⟨i1, h⟩) fun h => ⟨i2, h⟩))

/-- The case that `T` does not project to the lines of the two sides at `c 0`. -/
theorem peak_generic (hc : Function.Injective c) (A : Turns w O c σ u) (H : Tops w O T c u) (hT : Inward O w T) (h1 : D u (w (c (Fin.last _))) (w (c 0)) T ≠ 0) (h2 : D u (w (c 0)) (w (c 1)) T ≠ 0) :
    IsLocallyRupert (univ.image (V T w)) := by
  have a1 := A.next _ (hc.ne one_ne.symm)
  have σ0 : σ ≠ 0 := by rintro rfl; simp at a1
  have u0 : u ≠ 0 := by rintro rfl; simp [D, det3] at a1
  have l1 := Fin.last_add_one (k + 2)
  have base : 0 < σ * D u (w (c 0)) (w (c 1)) (w (c (Fin.last _))) := by
    have := A.all 0 (c (Fin.last _)) (hc.ne last_ne) (by rw [zero_add]; exact hc.ne one_ne_last.symm)
    rwa [zero_add] at this
  have zl : (0 : Fin (k + 3)) - 1 = Fin.last _ := by rw [sub_eq_iff_eq_add, l1]
  rcases lt_or_gt_of_ne (mul_ne_zero σ0 h1) with h1 | h1 <;> rcases lt_or_gt_of_ne (mul_ne_zero σ0 h2) with h2 | h2
  · -- `T` replaces `c 0`
    refine locallyRupert_of_outline (by omega) (corner_injective hc (.inl rfl)) (outline_of_sign (σ := σ) (c := corner c 0) u0 fun i j j1 j2 => ?_) 0 fun i i1 _ => ?_
    · by_cases i0 : i = 0
      · subst i0
        rw [zero_add, corner_ne _ one_ne] at j2 ⊢
        rw [corner_zero] at j1 ⊢
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 j1
        exact A.to_next hc hT h2 j fun e => j2 (by rw [e])
      by_cases i1 : i = Fin.last _
      · subst i1
        rw [l1, corner_zero] at j2 ⊢
        rw [corner_ne _ last_ne] at j1 ⊢
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 j2
        exact A.from_last hc hT h1 j fun e => j1 (by rw [e])
      rw [corner_ne _ (add_ne i1)] at j2 ⊢
      rw [corner_ne _ i0] at j1 ⊢
      induction j using Fin.cases with
      | zero => exact A.tip_pos hT i i0 i1
      | succ j => exact A.all i j (fun e => j1 (by rw [e])) fun e => j2 (by rw [e])
    · rcases H.corners i i1 with rfl | rfl | ⟨i2, h⟩ | ⟨i2, h⟩
      · left; rw [sub_self, corner_zero, corner_ne _ one_ne]; exact H.t1
      · right; rw [l1, corner_zero, corner_ne _ last_ne]; exact H.t2
      · left; rw [corner_ne _ i1, corner_ne _ (sub_ne_zero.2 i2)]; exact h
      · right; rw [corner_ne _ i1, corner_ne _ (add_ne i2)]; exact h
  · -- `T` is a new corner before `c 0`
    have side0 : ∀ j, j ≠ c 0 → j ≠ c 1 → 0 < σ * D u (w (c 0)) (w (c 1)) (w j) := fun j j1 j2 => by
      have := A.all 0 j j1 (by rw [zero_add]; exact j2)
      rwa [zero_add] at this
    refine locallyRupert_of_outline (by omega) (R_injective hc) (outline_insert u0 A.all (A.from_last hc hT h1) (fun j hj => ?_) fun i hi => ?_) 0 fun i i1 i2 => ?_
    · have t3 : 0 < σ * D u (w (c 0)) (w (c (Fin.last _))) T := by rw [D_swap]; linarith
      rw [D_cyc]
      by_cases j3 : j = c (Fin.last _)
      · rw [j3]; exact t3
      refine wedge base h2 t3 ?_ ?_
      · by_cases j4 : j = c 1
        · rw [j4, D_right, mul_zero]
        · exact (side0 j hj j4).le
      · have := A.all (Fin.last _) j j3 (by rw [l1]; exact hj)
        rw [l1, D_cyc] at this; exact this
    · by_cases i0 : i = 0
      · rw [i0, zero_add]; exact h2
      · exact A.tip_pos hT i i0 hi
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 i1
      have i0 : i ≠ 0 := fun e => i2 (by rw [e, zero_add, Fin.succ_zero_eq_one])
      rcases H.corners i i0 with rfl | rfl | ⟨i2, h⟩ | ⟨i2, h⟩
      · left; rw [succ_sub _ i0, sub_self]; exact H.b1
      · right; rw [last_add]; exact H.t2
      · left; rw [succ_sub _ i0]; exact h
      · right; rw [succ_add _ i2]; exact h
  · -- `T` is a new corner after `c 0`
    have inj : Function.Injective fun i => c (i + 1) := hc.comp (add_left_injective 1)
    have sideL : ∀ j, j ≠ c (Fin.last _) → j ≠ c 0 → 0 < σ * D u (w (c 0)) (w j) (w (c (Fin.last _))) := fun j j1 j2 => by
      have := A.all (Fin.last _) j j1 (by rw [l1]; exact j2)
      rwa [l1, D_cyc] at this
    refine locallyRupert_of_outline (by omega) (R_injective inj) (outline_insert (c := fun i => c (i + 1)) (σ := σ) u0 (fun i j => A.all (i + 1) j) (fun j hj => ?_) (fun j hj => ?_) fun i hi => ?_)
      (Fin.last _).succ fun i i1 i2 => ?_
    · simp only [l1] at hj ⊢
      have t3 : 0 < σ * D u (w (c 0)) T (w (c 1)) := by
        have e : D u (w (c 0)) T (w (c 1)) = -D u (w (c 0)) (w (c 1)) T := by simp only [D, det3, PiLp.sub_apply]; ring
        rw [e]; linarith
      by_cases j3 : j = c 1
      · rw [j3]; exact t3
      refine wedge' base ?_ t3 ?_ ?_
      · rw [← D_cyc]; exact h1
      · have := A.all 0 j hj (by rw [zero_add]; exact j3)
        rwa [zero_add] at this
      · by_cases j4 : j = c (Fin.last _)
        · rw [j4, D_right, mul_zero]
        · exact (sideL j j4 hj).le
    · simp only [zero_add] at hj ⊢
      exact A.to_next hc hT h2 j hj
    · change 0 < σ * D u (w (c (i + 1))) (w (c (i + 1 + 1))) T
      by_cases i1 : i + 1 = Fin.last _
      · rw [i1, l1]; exact h1
      · exact A.tip_pos hT (i + 1) (add_ne hi) i1
    · rw [last_add] at i2
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 i2
      have i0 : i ≠ Fin.last _ := fun e => i1 (by rw [e])
      by_cases i3 : i = 0
      · subst i3
        left; rw [zero_sub']; change ⟪w (c (0 + 1)), u⟫ < ⟪T, u⟫; rw [zero_add]; exact H.t1
      rcases H.corners (i + 1) (add_ne i0) with e | e | ⟨i2, h⟩ | ⟨i2, h⟩
      · exact absurd (by rwa [add_eq_right] at e) i3
      · right; rw [succ_add _ i0]; change ⟪w (c (i + 1)), u⟫ < ⟪w (c (i + 1 + 1)), u⟫; rw [e, l1]; exact H.b2
      · left; rw [succ_sub _ i3]; change ⟪w (c (i + 1)), u⟫ < ⟪w (c (i - 1 + 1)), u⟫; rw [sub_add_cancel]; rwa [add_sub_cancel_right] at h
      · right; rw [succ_add _ i0]; exact h
  · -- `T` is hidden
    refine locallyRupert_of_outline (by omega) ((Fin.succ_injective _).comp hc) (outline_of_sign (σ := σ) u0 fun i j j1 j2 => ?_) 0 fun i i1 _ => ?_
    · induction j using Fin.cases with
      | zero =>
        change 0 < σ * D u (w (c i)) (w (c (i + 1))) T
        by_cases i0 : i = 0
        · rw [i0, zero_add]; exact h2
        by_cases i1 : i = Fin.last _
        · rw [i1, l1]; exact h1
        exact A.tip_pos hT i i0 i1
      | succ j => exact A.all i j (fun e => j1 (by rw [e]; rfl)) fun e => j2 (by rw [e]; rfl)
    · change ⟪w (c i), u⟫ < ⟪w (c (i - 1)), u⟫ ∨ ⟪w (c i), u⟫ < ⟪w (c (i + 1)), u⟫
      rcases H.corners i i1 with rfl | rfl | ⟨i2, h⟩ | ⟨i2, h⟩
      · left; rw [sub_self]; exact H.b1
      · right; rw [l1]; exact H.b2
      · exact .inl h
      · exact .inr h

theorem Turns.near (A : Turns w O c σ u) : ∀ᶠ v in 𝓝 u, Turns w O c σ v := by
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' => near_D _ _ _ (A.all i j h h'),
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h => near_D _ _ _ (A.prev j h),
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h => near_D _ _ _ (A.next j h),
    eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' => near_D _ _ _ (A.tip i h h')] with v h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem Tops.near (H : Tops w O T c u) : ∀ᶠ v in 𝓝 u, Tops w O T c v := by
  filter_upwards [eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h =>
      (H.other i h).elim (fun h => (near_lt _ _ h).mono fun _ => Or.inl) fun h => (near_lt _ _ h).mono fun _ => Or.inr,
    near_lt _ _ H.t1, near_lt _ _ H.t2, near_lt _ _ H.b1, near_lt _ _ H.b2] with v h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

theorem peak (hc : Function.Injective c) (A : Turns w O c σ u) (H : Tops w O T c u) (hT : Inward O w T) (h1 : cross (w (c 0) - w (c (Fin.last _))) (T - w (c (Fin.last _))) ≠ 0)
    (h2 : cross (w (c 1) - w (c 0)) (T - w (c 0)) ≠ 0) : IsLocallyRupert (univ.image (V T w)) := by
  obtain ⟨v, ⟨A', H'⟩, k1⟩ := exists_apart h1 (A.near.and H.near)
  have c1 : Continuous fun v : ℝ³ => D v (w (c (Fin.last _))) (w (c 0)) T := by unfold D det3; fun_prop
  obtain ⟨v', ⟨⟨A'', H''⟩, k1'⟩, k2⟩ := exists_apart h2 ((A'.near.and H'.near).and (c1.continuousAt.eventually_ne k1))
  exact peak_generic hc A'' H'' hT k1' k2

/-! ## The statements -/

theorem inward {y : ℝ³} (hy : y ∈ convexHull ℝ (insert O (Set.range w))) (s0 : 0 ≤ s) (s1 : s < 1) : Inward O w (O + s • (y - O)) :=
  ⟨y, by rw [V, Fin.range_cons]; exact hy, s, s0, s1, rfl⟩

theorem _root_.MinimalityExtra.hiddenVertexMovesInwardIsLocallyRupert : HiddenVertexMovesInwardIsLocallyRupert :=
  fun _ _ _ _ _ _ _ _ _ hc ho hp hy s0 s1 => hidden hc ho hp (inward hy s0 s1)

theorem _root_.MinimalityExtra.valleyMovesInwardIsLocallyRupert : ValleyMovesInwardIsLocallyRupert := by
  intro n k w O y u s c p hc h1 x r T h2 hp n1 n2 hy s0 s1 hT
  obtain ⟨σ, A⟩ := areas hc h1 h2
  exact valley hc A ⟨hp, n1, n2, hT⟩ (inward hy s0 s1)

theorem cross_ne {a b z : ℝ³} (hab : a ≠ b) (h : ¬ Collinear ℝ {a, b, z}) : cross (b - a) (z - a) ≠ 0 := fun h0 => by
  obtain ⟨t, rfl⟩ := exists_line hab h0
  refine h (collinear_iff_of_mem (p₀ := a) (by simp) |>.2 ⟨b - a, ?_⟩)
  rintro _ (rfl | rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨t, by rw [vadd_eq_add, add_comm]⟩

theorem _root_.MinimalityExtra.peakMovesInwardIsLocallyRupert : PeakMovesInwardIsLocallyRupert := by
  intro n k w O y u s c hc h1 x r T h2 hp hy s0 s1 h
  obtain ⟨a1, a2, a3⟩ := h 1 (by simp)
  obtain ⟨b1, b2, b3⟩ := h (Fin.last _) (by simp)
  obtain ⟨σ, A⟩ := turns hc h1 h2
  exact peak hc A ⟨hp, a1, b1, a2, b2⟩ (inward hy s0 s1) (cross_ne (fun e => b2.ne (by rw [e])) (by rwa [Set.insert_comm])) (cross_ne (fun e => a2.ne (by rw [e])) a3)

theorem _root_.MinimalityExtra.rightAngledPeakMovesInwardIsLocallyRupert : RightAngledPeakMovesInwardIsLocallyRupert := by
  intro n k w p t a b i j l c p0 hr hij hjl hil hc ci cj cl a0 b0 u x r h1 h2 hp t0 t1 ha hb
  have W : ∀ m, 0 < ‖p m‖ ^ 2 := fun m => pow_pos (norm_pos_iff.2 (p0 m)) 2
  have eT : ∑ m, t m • p m = t i • p i + t j • p j + t l • p l := by
    revert hij hjl hil; fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [Fin.sum_univ_three] <;> abel
  have et : ∑ m, t m = t i + t j + t l := LargeCoordinates.sum_three hij hjl hil t
  have T' : ∀ m, ⟪∑ m, t m • p m, p m⟫ = t m * ‖p m‖ ^ 2 := fun m => by
    rw [sum_inner, sum_eq_single m (fun m' _ h => by rw [real_inner_smul_left, hr _ _ h, mul_zero]) (by simp), real_inner_smul_left, real_inner_self_eq_norm_sq]
  -- a point on the line of two of the `p m` has coordinates with the sum `1`
  have far : ∀ m m', m ≠ m' → t m + t m' < 1 → ¬ Collinear ℝ {p m, p m', ∑ m, t m • p m} := fun m m' hm h1 h => by
    obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := p m) (by simp)).1 h
    obtain ⟨α, hα⟩ := hv (p m') (by simp)
    obtain ⟨β, hβ⟩ := hv (∑ m, t m • p m) (by simp)
    rw [vadd_eq_add] at hα hβ
    have f1 := congrArg (fun z => ⟪z, p m⟫) hα
    have f2 := congrArg (fun z => ⟪z, p m'⟫) hα
    have f3 := congrArg (fun z => ⟪z, p m⟫) hβ
    have f4 := congrArg (fun z => ⟪z, p m'⟫) hβ
    simp only [inner_add_left, real_inner_smul_left, hr _ _ hm, hr _ _ hm.symm, T', real_inner_self_eq_norm_sq] at f1 f2 f3 f4
    have W1 := W m
    have W2 := W m'
    have α0 : α ≠ 0 := by rintro rfl; linarith
    have e1 : (α * (1 - t m) - β) * ‖p m‖ ^ 2 = 0 := by linear_combination β * f1 - α * f3
    have e2 : (α * t m' - β) * ‖p m'‖ ^ 2 = 0 := by linear_combination α * f4 - β * f2
    have e3 := (mul_eq_zero.1 e1).resolve_right W1.ne'
    have e4 := (mul_eq_zero.1 e2).resolve_right W2.ne'
    have e5 := (mul_eq_zero.1 (by linear_combination e3 - e4 : α * (1 - t m - t m') = 0)).resolve_left α0
    linarith
  have hu : ∀ z : ℝ³, ⟪z, u⟫ = ⟪z, p i⟫ - a * ⟪z, p j⟫ - b * ⟪z, p l⟫ := fun z => by simp only [u, inner_sub_right, real_inner_smul_right]
  have ui : ⟪p i, u⟫ = ‖p i‖ ^ 2 := by rw [hu, hr _ _ hij, hr _ _ hil, real_inner_self_eq_norm_sq]; ring
  have uj : ⟪p j, u⟫ = -(a * ‖p j‖ ^ 2) := by rw [hu, hr _ _ hij.symm, hr _ _ hjl, real_inner_self_eq_norm_sq]; ring
  have ul : ⟪p l, u⟫ = -(b * ‖p l‖ ^ 2) := by rw [hu, hr _ _ hil.symm, hr _ _ hjl.symm, real_inner_self_eq_norm_sq]; ring
  have uT : ⟪∑ m, t m • p m, u⟫ = t i * ‖p i‖ ^ 2 - a * (t j * ‖p j‖ ^ 2) - b * (t l * ‖p l‖ ^ 2) := by rw [hu, T', T', T']
  have a1 := mul_pos a0 (W j)
  have b1 := mul_pos b0 (W l)
  have tj := mul_pos a1 (by linarith [t0 i, t0 l] : 0 < 1 - t j)
  have tl := mul_pos b1 (by linarith [t0 i, t0 j] : 0 < 1 - t l)
  -- `T` has a positive weight at `0`
  obtain ⟨y, hy, ey⟩ : ∃ y ∈ convexHull ℝ (insert (0 : ℝ³) (Set.range w)), ∑ m, t m • p m = 0 + (∑ m, t m) • (y - 0) := by
    have s0 : 0 ≤ ∑ m, t m := sum_nonneg fun m _ => t0 m
    rcases s0.eq_or_lt with h | h
    · refine ⟨0, subset_convexHull ℝ _ (Set.mem_insert _ _), ?_⟩
      have := (sum_eq_zero_iff_of_nonneg fun m _ => t0 m).1 h.symm
      rw [sum_eq_zero fun m hm => by rw [this m hm, zero_smul]]; simp
    · refine ⟨∑ m, (t m / ∑ m, t m) • p m, (convex_convexHull ℝ _).sum_mem (fun m _ => div_nonneg (t0 m) s0) (by rw [← sum_div, div_self h.ne']) fun m _ => subset_convexHull ℝ _ (.inr ?_), ?_⟩
      · have : m = i ∨ m = j ∨ m = l := (by decide : ∀ i j l m : Fin 3, i ≠ j → j ≠ l → i ≠ l → m = i ∨ m = j ∨ m = l) i j l m hij hjl hil
        rcases this with rfl | rfl | rfl
        exacts [⟨_, ci⟩, ⟨_, cj⟩, ⟨_, cl⟩]
      · rw [zero_add, sub_zero, smul_sum]
        exact sum_congr rfl fun m _ => by rw [smul_smul, mul_div_cancel₀ _ h.ne']
  have key := MinimalityExtra.peakMovesInwardIsLocallyRupert n k w 0 y u (∑ m, t m) c hc h1 h2 hp hy (sum_nonneg fun m _ => t0 m) t1
  rw [← ey] at key
  refine key fun m hm => ?_
  rw [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl
  · rw [ci, cj, ui, uj, uT]
    exact ⟨by linarith, by linarith [W i], far _ _ hij (by linarith [t0 l])⟩
  · rw [ci, cl, ui, ul, uT]
    exact ⟨by linarith, by linarith [W i], far _ _ hil (by linarith [t0 j])⟩

end Moves

section LowerTips

open TipPiercing LargeCoordinates

variable {p : Fin 3 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {c h t r : Fin 3 → ℝ} {i j k : Fin 3} {z : ℝ}

/-! ## A lower tip -/

/-- The coefficients for the tip `∑ l, t l • p l`. -/
noncomputable def low (q : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ) (i l : Fin 3) : ℝ := q i l + (∑ m, q i m - 1) / (1 - ∑ m, t m) * t l

theorem low_sum (ht : ∑ m, t m < 1) (i : Fin 3) : ∑ l, low q t i l - 1 = (∑ m, q i m - 1) / (1 - ∑ m, t m) := by
  have F := (sub_pos.2 ht).ne'
  simp only [low]
  rw [sum_add_distrib, ← mul_sum]
  field_simp; ring

theorem low_comb (ht : ∑ m, t m < 1) (b : Fin 3 → ℝ) (i : Fin 3) :
    ∑ m, (b m - ∑ l, b l * t l) * low q t i m = ∑ m, b m * q i m - ∑ l, b l * t l := by
  have F := (sub_pos.2 ht).ne'
  have e := low_sum (q := q) ht i
  have e1 : ∑ m, b m * low q t i m = ∑ m, b m * q i m + (∑ m, q i m - 1) / (1 - ∑ m, t m) * ∑ l, b l * t l := by
    simp only [low]; rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun m _ => by ring
  have e2 : ∑ m, low q t i m = (∑ m, q i m - 1) / (1 - ∑ m, t m) + 1 := by linarith
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  rw [e1, e2]; ring

theorem weight_lt (h0 : ∀ l, 0 ≤ t l) (ht : ∑ m, t m < 1) {b : Fin 3 → ℝ} (hb : ∀ l, b l ≤ 1) : ∑ l, b l * t l < 1 :=
  (sum_le_sum fun l _ => mul_le_of_le_one_left (h0 l) (hb l)).trans_lt ht

/-- The faces persist. -/
theorem low_shape (S : Shape q n c) (h0 : ∀ l, 0 ≤ t l) (ht : ∑ m, t m < 1) :
    Shape (low q t) (fun i l => (n i l - ∑ m, n i m * t m) / (1 - ∑ m, n i m * t m)) (fun i => (1 - ∑ m, t m) * c i + t i) := by
  have F := sub_pos.2 ht
  have E : ∀ i, 0 < (∑ m, q i m - 1) / (1 - ∑ m, t m) := fun i => div_pos (Shape.R_pos S i) F
  have FE : ∀ i, (1 - ∑ m, t m) * ((∑ m, q i m - 1) / (1 - ∑ m, t m)) = ∑ m, q i m - 1 := fun i => mul_div_cancel₀ _ F.ne'
  have N : ∀ i, 0 < 1 - ∑ m, n i m * t m := fun i => sub_pos.2 (weight_lt h0 ht fun l => by
    by_cases e : i = l
    · rw [← e, S.one]
    · exact (S.face i l e).1.le)
  have V : ∀ i l, ∑ m, (n i m - ∑ m, n i m * t m) / (1 - ∑ m, n i m * t m) * low q t l m = (∑ m, n i m * q l m - ∑ m, n i m * t m) / (1 - ∑ m, n i m * t m) := fun i l => by
    rw [← low_comb ht (n i) l, sum_div]; exact sum_congr rfl fun m _ => by ring
  constructor
  · intro i l; exact add_pos_of_pos_of_nonneg (S.pos i l) (mul_nonneg (E i).le (h0 l))
  · intro i; exact add_pos_of_pos_of_nonneg (mul_pos F (S.c_pos i)) (h0 i)
  · intro i
    rw [low_sum ht, low]
    linear_combination c i * FE i + S.diag i
  · intro i l hil
    rw [low_sum ht, low]
    linear_combination (exp := 1) S.off i l hil + c i * FE l
  · intro i; rw [S.one, div_self (N i).ne']
  · intro i l hil
    refine ⟨?_, ?_⟩
    · rw [div_lt_one (N i)]; linarith [(S.face i l hil).1]
    · rw [V, (S.face i l hil).2, div_self (N i).ne']
  · intro i
    rw [V, div_lt_one (N i)]; linarith [S.below i]

theorem low_top (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (h0 : ∀ l, 0 ≤ t l) (ht : ∑ m, t m < 1) (i : Fin 3) :
    (h i - ∑ m, h m * t m) / (1 - ∑ m, h m * t m) < 1 ∧ ∑ m, (h m - ∑ m, h m * t m) / (1 - ∑ m, h m * t m) * low q t i m = 1 := by
  have N := sub_pos.2 (weight_lt h0 ht fun l => (hh l).1.le)
  refine ⟨by rw [div_lt_one N]; linarith [(hh i).1], ?_⟩
  have e := low_comb (q := q) ht h i
  rw [(hh i).2] at e
  have e' : ∑ m, (h m - ∑ m, h m * t m) / (1 - ∑ m, h m * t m) * low q t i m = (∑ m, (h m - ∑ m, h m * t m) * low q t i m) / (1 - ∑ m, h m * t m) := by
    rw [sum_div]; exact sum_congr rfl fun m _ => by ring
  rw [e', e, div_self N.ne']

/-- The coordinates of a direction change by an affine map. -/
theorem low_P (S : Shape q n c) (ht : ∑ m, t m < 1) (i l : Fin 3) : P (low q t) i l = (1 - ∑ m, t m) * P q i l + t l := by
  have F := (sub_pos.2 ht).ne'
  have R := (Shape.R_pos S i).ne'
  rw [P, P, low_sum ht, low]
  field_simp

/-- So the conditions for a view between two edge views remain true. -/
theorem low_between (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h0 : ∀ l, 0 ≤ t l) (ht : ∑ m, t m < 1) (B : Between q i j k z r) :
    Between (low q t) i j k z (fun l => (1 - ∑ m, t m) * r l + t l) := by
  have F := (sub_pos.2 ht).le
  have T := sum_three hij hjk hik t
  constructor <;> (try simp only [low_P S ht])
  · exact B.z0
  · exact B.z1
  · linear_combination (1 - ∑ m, t m) * B.sum - T
  · exact add_nonneg (mul_nonneg F B.n0) (h0 i)
  · linarith [mul_le_mul_of_nonneg_left B.m0 F]
  · linarith [mul_le_mul_of_nonneg_left B.l1 F]
  · linarith [mul_le_mul_of_nonneg_left B.m1 F]
  · linarith [mul_le_mul_of_nonneg_left B.l2 F]
  · linarith [mul_le_mul_of_nonneg_left B.m2 F]
  · rcases B.tie with e | ⟨e1, e2⟩
    · exact .inl (by rw [e])
    · exact .inr ⟨by rw [e1]; ring, by rw [e2]; ring⟩

/-- The vector to a point with the coordinates `a`, from the new tip. -/
theorem from_tip (a : Fin 3 → ℝ) : ∑ m, a m • (p m - ∑ l, t l • p l) = ∑ m, a m • p m - (∑ m, a m) • ∑ l, t l • p l := by
  simp only [smul_sub, sum_sub_distrib, sum_smul]

theorem from_tip_low (ht : ∑ m, t m < 1) (i : Fin 3) : ∑ m, low q t i m • (p m - ∑ l, t l • p l) = ∑ m, q i m • p m - ∑ l, t l • p l := by
  rw [from_tip, show ∑ m, low q t i m = (∑ m, q i m - 1) / (1 - ∑ m, t m) + 1 by linarith [low_sum (q := q) ht i]]
  simp only [low, add_smul, sum_add_distrib, mul_smul, ← smul_sum]
  module

theorem low_independent (hp : LinearIndependent ℝ p) (ht : ∑ m, t m < 1) : LinearIndependent ℝ fun m => p m - ∑ l, t l • p l := by
  rw [Fintype.linearIndependent_iff] at hp ⊢
  intro g hg
  rw [from_tip] at hg
  have e := hp (fun m => g m - (∑ m, g m) * t m) (by simp only [sub_smul, sum_sub_distrib, mul_smul, ← smul_sum]; exact hg)
  have G : (∑ m, g m) * (1 - ∑ m, t m) = 0 := by
    have : ∑ m, (g m - (∑ m, g m) * t m) = 0 := sum_eq_zero fun m _ => e m
    rw [sum_sub_distrib, ← mul_sum] at this
    linarith
  have G0 := (mul_eq_zero.1 G).resolve_right (sub_pos.2 ht).ne'
  intro m
  have := e m
  rwa [G0, zero_mul, sub_zero] at this

theorem image_low (ht : ∑ m, t m < 1) (h : IsLocallyRupert (tipAndTwoTriangles (fun m => p m - ∑ l, t l • p l) (low q t))) :
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ univ.image fun i => ∑ m, q i m • p m) := by
  have := isLocallyRupert_image_add (∑ l, t l • p l) _ h
  rw [tipAndTwoTriangles, image_union, image_image] at this
  simp only [image_insert, image_singleton, add_zero, add_sub_cancel, from_tip_low ht] at this
  convert this using 3
  ext1 i
  simp only [Function.comp, add_sub_cancel]

/-- **The view between two edge views, for every lower tip.** -/
theorem unimodal_low {u : ℝ³} (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h0 : ∀ l, 0 ≤ t l) (ht : ∑ m, t m < 1) (B : Between q i j k z r) (hu : u = ∑ l, r l • p l) (h1 : ⟪p j, u⟫ < ⟪∑ m, q k m • p m, u⟫)
    (h2 : ⟪p k, u⟫ < ⟪∑ m, q j m • p m, u⟫ ∨ ⟪∑ m, q k m • p m, u⟫ < ⟪∑ m, q j m • p m, u⟫) :
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ univ.image fun i => ∑ m, q i m • p m) := by
  have F := sub_pos.2 ht
  have eu : (1 - ∑ m, t m) • u = ∑ l, ((1 - ∑ m, t m) * r l + t l) • (p l - ∑ l, t l • p l) := by
    rw [from_tip, show ∑ l, ((1 - ∑ m, t m) * r l + t l) = 1 by rw [sum_add_distrib, ← mul_sum, sum_three hij hjk hik r, B.sum]; ring, hu]
    simp only [add_smul, sum_add_distrib, mul_smul, ← smul_sum]
    module
  have lt : ∀ a b : ℝ³, ⟪a, u⟫ < ⟪b, u⟫ → ⟪a - ∑ l, t l • p l, (1 - ∑ m, t m) • u⟫ < ⟪b - ∑ l, t l • p l, (1 - ∑ m, t m) • u⟫ := fun a b h => by
    rw [real_inner_smul_right, real_inner_smul_right, inner_sub_left, inner_sub_left]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right h _) F
  refine image_low ht (unimodal_general (low_independent hp ht) (low_shape S h0 ht) (low_top hh h0 ht) hij hjk hik ((low_between S hij hjk hik h0 ht B).view (low_shape S h0 ht) (low_top hh h0 ht) hij hjk hik) eu ?_ ?_)
  · rw [from_tip_low ht]; exact lt _ _ h1
  · rw [from_tip_low ht, from_tip_low ht]; exact h2.imp (lt _ _) (lt _ _)

/-- **Below right angles, with a reciprocal pair of large coefficients.** -/
theorem pair_low (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h0 : ∀ l, 0 ≤ t l) (ht : ∑ m, t m < 1) (q1 : 1 ≤ q j k) (q2 : 1 ≤ q k j) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (h1 : (1 - z) * P q j j + z * P q k j ≤ P q i j) (h2 : (1 - z) * P q j k + z * P q k k ≤ P q i k)
    (h3 : (1 - z) * P q j j + z * P q k j + ((1 - z) * P q j k + z * P q k k) ≤ 1) :
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ univ.image fun i => ∑ m, q i m • p m) := by
  obtain ⟨r, B⟩ := exists_between hij hjk hik (Shape.R_pos S) z0 z1 h1 h2 h3 (P_pos S i i)
  have r1 : 0 < r j := (P_pos S j j).trans_le (mean_lt z0 z1 le_rfl (Shape.P_lt S hjk) B.l1)
  have r2 : 0 < r k := (P_pos S k k).trans_le (mean_lt (z := 1 - z) (s := P q k k) (t := P q j k) (by linarith) (by linarith) le_rfl (Shape.P_lt S hjk.symm) (by linarith [B.l2]))
  exact unimodal_low hp S hh hij hjk hik h0 ht B rfl (higher hij hjk hik hp hr B.n0 r1 r2 S.pos q2 rfl) (.inl (higher hik hjk.symm hij hp hr B.n0 r2 r1 S.pos q1 rfl))

/-- With three large coefficients there is a number `z` for `pair_low`. The solid does not occur here. -/
theorem exists_z (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (q1 : 1 ≤ q j i) (hq : 1 ≤ q k i ∨ P q j k ≤ P q i k) :
    ∃ z, 0 ≤ z ∧ z ≤ 1 ∧ (1 - z) * P q j j + z * P q k j ≤ P q i j ∧ (1 - z) * P q j k + z * P q k k ≤ P q i k ∧
      (1 - z) * P q j j + z * P q k j + ((1 - z) * P q j k + z * P q k k) ≤ 1 := by
  have s1 := two_le S hij hjk hik j q1
  rcases le_or_gt (P q j k) (P q i k) with h2 | h2
  · exact ⟨0, le_rfl, zero_le_one, by linarith [Shape.P_lt S hij.symm], by linarith, by linarith⟩
  · have s2 := two_le S hij hjk hik k (hq.resolve_right (not_le.2 h2))
    have o1 := Shape.P_lt S (l := i) (m := k) hik.symm
    have Q : 0 < P q j k - P q k k := by linarith
    obtain ⟨z, hz⟩ : ∃ z, z = (P q j k - P q i k) / (P q j k - P q k k) := ⟨_, rfl⟩
    have ez : z * (P q j k - P q k k) = P q j k - P q i k := by rw [hz, div_mul_cancel₀ _ Q.ne']
    have z0 : 0 ≤ z := by rw [hz]; exact div_nonneg (by linarith) Q.le
    have z1 : z ≤ 1 := by rw [hz, div_le_one Q]; linarith
    -- the plane of `p i`, `A j`, `A k`
    have pl : ∀ l, (1 - n i j) * P q l j + (1 - n i k) * P q l k = (∑ m, q l m - ∑ m, n i m * q l m) / (∑ m, q l m - 1) := fun l => by
      rw [P, P, sum_three hij hjk hik fun m => n i m * q l m, sum_three hij hjk hik fun m => q l m, S.one]; ring
    have pj := pl j
    have pk := pl k
    have pi := pl i
    rw [(S.face i j hij).2, div_self (Shape.R_pos S j).ne'] at pj
    rw [(S.face i k hik).2, div_self (Shape.R_pos S k).ne'] at pk
    have pi' : 1 < (1 - n i j) * P q i j + (1 - n i k) * P q i k := by
      rw [pi, lt_div_iff₀ (Shape.R_pos S i)]; linarith [S.below i]
    have e2 : (1 - z) * P q j k + z * P q k k = P q i k := by linarith
    have a1 := sub_pos.2 (S.face i j hij).1
    refine ⟨z, z0, z1, ?_, e2.le, ?_⟩
    · refine le_of_mul_le_mul_left ?_ a1
      have : (1 - n i j) * ((1 - z) * P q j j + z * P q k j) + (1 - n i k) * ((1 - z) * P q j k + z * P q k k) = 1 := by linear_combination (1 - z) * pj + z * pk
      rw [e2] at this
      linarith
    · linarith [mul_nonneg z0 (sub_nonneg.2 s2), mul_nonneg (sub_nonneg.2 z1) (sub_nonneg.2 s1)]

theorem three_low (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h0 : ∀ l, 0 ≤ t l) (ht : ∑ m, t m < 1) (q1 : 1 ≤ q j i) (q2 : 1 ≤ q j k) (q3 : 1 ≤ q k j) (hq : 1 ≤ q k i ∨ P q j k ≤ P q i k) :
    IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ univ.image fun i => ∑ m, q i m • p m) := by
  obtain ⟨z, z0, z1, h1, h2, h3⟩ := exists_z S hij hjk hik q1 hq
  exact pair_low hp S hh hr hij hjk hik h0 ht q2 q3 z0 z1 h1 h2 h3

theorem _root_.MinimalityExtra.viewBetweenTwoEdgeViewsForLowerTipsIsLocallyRupert : ViewBetweenTwoEdgeViewsForLowerTipsIsLocallyRupert := by
  intro p q b c H t i j k z r hp S hH h0 ht hij hjk hik z0 z1 a A u e1 e2 e3 e4 e5 e6 e7 e8 h1 h2
  exact unimodal_low hp (shape_of S) hH hij hjk hik h0 ht ⟨z0, z1, e1, e2, e3, e4, e5, e6, e7, e8⟩ rfl h1 h2

theorem _root_.MinimalityExtra.reciprocalLargePairBelowRightAnglesIsLocallyRupert : ReciprocalLargePairBelowRightAnglesIsLocallyRupert := by
  intro p q b c H t i j k z hp S hH hr h0 ht hij hjk hik q1 q2 z0 z1 a h1 h2 h3
  refine pair_low hp (shape_of S) hH hr hij hjk hik h0 ht q1 q2 z0 z1 h1 h2 ?_
  have e : (1 - z) * (P q j j + P q j k) + z * (P q k j + P q k k) ≤ 1 := h3
  linarith

theorem _root_.MinimalityExtra.threeLargeCoefficientsBelowRightAnglesIsLocallyRupert : ThreeLargeCoefficientsBelowRightAnglesIsLocallyRupert :=
  fun _ _ _ _ _ _ _ _ _ hp S hH hr h0 ht hij hjk hik q1 q2 q3 h => three_low hp (shape_of S) hH hr hij hjk hik h0 ht q1 q2 q3 h

theorem _root_.MinimalityExtra.fiveLargeCoefficientsBelowRightAnglesIsLocallyRupert : FiveLargeCoefficientsBelowRightAnglesIsLocallyRupert := by
  intro p q b c H t i j hp S hH hr h0 ht h
  -- the rows `j'`, `k'` do not contain the exception
  obtain ⟨j', k', h1, h2, h3⟩ : ∃ j' k' : Fin 3, i ≠ j' ∧ j' ≠ k' ∧ i ≠ k' := (by decide : ∀ i : Fin 3, ∃ j' k' : Fin 3, i ≠ j' ∧ j' ≠ k' ∧ i ≠ k') i
  have L : ∀ l m, l ≠ m → i ≠ l → 1 ≤ q l m := fun l m hlm hl => h l m hlm fun e => hl (congrArg Prod.fst e).symm
  exact three_low hp (shape_of S) hH hr h1 h2 h3 h0 ht (L _ _ h1.symm h1) (L _ _ h2 h1) (L _ _ h2.symm h3) (.inl (L _ _ h3.symm h3))

/-! ## Examples -/

theorem quarter (l : Fin 3) : (0 : ℝ) ≤ (fun _ : Fin 3 => (1 / 4 : ℝ)) l := by norm_num
theorem quarter_sum : ∑ l, (fun _ : Fin 3 => (1 / 4 : ℝ)) l < 1 := by norm_num [Fin.sum_univ_three]

/-- The conditions of `ThreeLargeCoefficientsBelowRightAnglesIsLocallyRupert` can be satisfied. -/
theorem threeLarge_low (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) :
    IsLocallyRupert ({∑ l, (1 / 4 : ℝ) • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, threeLarge l m • p m) :=
  MinimalityExtra.threeLargeCoefficientsBelowRightAnglesIsLocallyRupert p _ _ _ _ (fun _ => 1 / 4) 0 1 2 hp threeLarge_faces threeLarge_top hr quarter quarter_sum (by decide) (by decide) (by decide) (by norm_num [threeLarge])
    (by norm_num [threeLarge]) (by norm_num [threeLarge]) (.inr (by norm_num [threeLarge, Fin.sum_univ_three]))

/-- The conditions of `ReciprocalLargePairBelowRightAnglesIsLocallyRupert` can be satisfied. -/
theorem sixLarge_low (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) :
    IsLocallyRupert ({∑ l, (1 / 4 : ℝ) • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, sixLarge l m • p m) := by
  refine MinimalityExtra.reciprocalLargePairBelowRightAnglesIsLocallyRupert p _ _ _ _ (fun _ => 1 / 4) 0 1 2 (1 / 2) hp sixLarge_faces sixLarge_top hr quarter quarter_sum (by decide) (by decide) (by decide) ?_ ?_ (by norm_num) (by norm_num)
    ?_ ?_ ?_ <;> norm_num [sixLarge, Fin.sum_univ_three]

/-- The conditions of `FiveLargeCoefficientsBelowRightAnglesIsLocallyRupert` can be satisfied. -/
theorem sixLarge_low' (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) :
    IsLocallyRupert ({∑ l, (1 / 4 : ℝ) • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, sixLarge l m • p m) := by
  refine MinimalityExtra.fiveLargeCoefficientsBelowRightAnglesIsLocallyRupert p _ _ _ _ (fun _ => 1 / 4) 0 1 hp sixLarge_faces sixLarge_top hr quarter quarter_sum fun l m h _ => ?_
  fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | norm_num [sixLarge]

/-- The conditions of `ViewBetweenTwoEdgeViewsForLowerTipsIsLocallyRupert` can be satisfied. -/
theorem sixLarge_low_view (hp : LinearIndependent ℝ p) (hr : ∀ l m, ⟪p l, p m⟫ = if l = m then 1 else 0) :
    IsLocallyRupert ({∑ l, (1 / 4 : ℝ) • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, sixLarge l m • p m) := by
  have N : ∀ l, ‖p l‖ = 1 := fun l => by
    have := hr l l
    simp only [real_inner_self_eq_norm_sq, ite_true] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  refine MinimalityExtra.viewBetweenTwoEdgeViewsForLowerTipsIsLocallyRupert p _ _ _ _ (fun _ => 1 / 4) 0 1 2 (1 / 2) ![1 / 8, 7 / 16, 7 / 16] hp sixLarge_faces sixLarge_top quarter quarter_sum (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inr ?_) ?_ (.inl ?_) <;>
    norm_num [sixLarge, Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hr, N]

/-- The three neighbors of a corner of a square. -/
noncomputable def square3 : Fin 3 → ℝ³ := ![!₂[1, 0, 0], !₂[0, 1, 1], !₂[-1, 0, 0]]

/-- The conditions of `ValleyMovesInwardIsLocallyRupert` can be satisfied: `O = (0, -1, -1)` moves toward the opposite corner. -/
theorem square3_isLocallyRupert : IsLocallyRupert (univ.image (Fin.cons (!₂[0, -1, -1] + (1 / 4 : ℝ) • (!₂[0, 1, 1] - !₂[0, -1, -1])) square3 : Fin 4 → ℝ³)) := by
  have u0 : (!₂[0, 0, 1] : ℝ³) ≠ 0 := fun h => by simpa using congrFun (congrArg WithLp.ofLp h) 2
  refine MinimalityExtra.valleyMovesInwardIsLocallyRupert 3 0 square3 !₂[0, -1, -1] !₂[0, 1, 1] !₂[0, 0, 1] (1 / 4) id 2 Function.injective_id (outline_of_sign (σ := 1) u0 fun i j h1 h2 => ?_)
    (outline_of_sign (σ := 1) u0 fun i j h1 h2 => ?_) (fun i h1 h2 => ?_) ?_ ?_ (subset_convexHull ℝ _ (.inr ⟨1, rfl⟩)) (by norm_num) (by norm_num) (.inl ?_)
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | simp [S, det3, square3]
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | simp [S, det3, square3]
  · fin_cases i
    · left; change ⟪(!₂[0, -1, -1] : ℝ³), _⟫ < ⟪(!₂[-1, 0, 0] : ℝ³), _⟫; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
    · right; change ⟪(!₂[1, 0, 0] : ℝ³), _⟫ < ⟪(!₂[0, 1, 1] : ℝ³), _⟫; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
    · exact absurd rfl h1
    · exact absurd rfl h2
  · change ⟪(!₂[0, -1, -1] : ℝ³), _⟫ < ⟪(!₂[1, 0, 0] : ℝ³), _⟫; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
  · change ⟪(!₂[0, -1, -1] : ℝ³), _⟫ < ⟪(!₂[-1, 0, 0] : ℝ³), _⟫; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
  · change _ < ⟪(!₂[-1, 0, 0] : ℝ³), _⟫; norm_num [PiLp.inner_apply, Fin.sum_univ_three]

/-- Three perpendicular vectors, and the vertex opposite to the first one. -/
noncomputable def corner4 : Fin 4 → ℝ³ := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 1, 1], !₂[0, 0, 1]]

/-- The conditions of `RightAngledPeakMovesInwardIsLocallyRupert` can be satisfied, and so can those of `PeakMovesInwardIsLocallyRupert`. -/
theorem corner4_isLocallyRupert : IsLocallyRupert (univ.image (Fin.cons (∑ m, (1 / 4 : ℝ) • (![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] : Fin 3 → ℝ³) m) corner4 : Fin 5 → ℝ³)) := by
  have eu : (![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] : Fin 3 → ℝ³) 0 - (1 / 4 : ℝ) • (![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] : Fin 3 → ℝ³) 1 - (1 / 4 : ℝ) • (![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] : Fin 3 → ℝ³) 2 =
      !₂[1, -(1 / 4), -(1 / 4)] := by ext i; fin_cases i <;> simp
  have u0 : (!₂[1, -(1 / 4), -(1 / 4)] : ℝ³) ≠ 0 := fun h => by simpa using congrFun (congrArg WithLp.ofLp h) 0
  refine MinimalityExtra.rightAngledPeakMovesInwardIsLocallyRupert 4 1 corner4 ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]] (fun _ => 1 / 4) (1 / 4) (1 / 4) 0 1 2 id (fun m h => ?_) (fun m m' h => ?_) (by decide) (by decide) (by decide)
    Function.injective_id rfl rfl rfl (by norm_num) (by norm_num) ?_ ?_ ?_ quarter quarter_sum ?_ ?_
  · have := congrFun (congrArg WithLp.ofLp h) m
    fin_cases m <;> simp at this
  · fin_cases m <;> fin_cases m' <;> first | exact absurd rfl h | simp [PiLp.inner_apply, Fin.sum_univ_three]
  · rw [eu]
    refine outline_of_sign (σ := 1) u0 fun i j h1 h2 => ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [S, det3, corner4]
  · rw [eu]
    refine outline_of_sign (σ := 1) (c := corner id 0) u0 fun i j h1 h2 => ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num [S, det3, corner4, corner]
  · rw [eu]
    intro m hm
    fin_cases m
    · exact absurd rfl hm
    · left; change ⟪(!₂[0, 1, 0] : ℝ³), _⟫ < ⟪(0 : ℝ³), _⟫; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
    · left; change ⟪(!₂[0, 1, 1] : ℝ³), _⟫ < ⟪(!₂[0, 1, 0] : ℝ³), _⟫; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
    · right; change ⟪(!₂[0, 0, 1] : ℝ³), _⟫ < ⟪(0 : ℝ³), _⟫; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- A unimodal square. -/
noncomputable def square4 : Fin 4 → ℝ³ := ![!₂[1, 0, 0], !₂[0, 1, 1], !₂[-1, 0, 0], !₂[0, -1, -1]]

/-- The conditions of `HiddenVertexMovesInwardIsLocallyRupert` can be satisfied: the tip of a pyramid moves toward a corner of the base. -/
theorem square4_isLocallyRupert : IsLocallyRupert (univ.image (Fin.cons (!₂[0, 0, 3] + (1 / 2 : ℝ) • (!₂[0, 1, 1] - !₂[0, 0, 3])) square4 : Fin 5 → ℝ³)) := by
  have u0 : (!₂[0, 0, 1] : ℝ³) ≠ 0 := fun h => by simpa using congrFun (congrArg WithLp.ofLp h) 2
  refine MinimalityExtra.hiddenVertexMovesInwardIsLocallyRupert 4 1 square4 !₂[0, 0, 3] !₂[0, 1, 1] !₂[0, 0, 1] (1 / 2) id 1 Function.injective_id (outline_of_sign (σ := 1) u0 fun i j h1 h2 => ?_)
    (fun i h1 h2 => ?_) (subset_convexHull ℝ _ (.inr ⟨1, rfl⟩)) (by norm_num) (by norm_num)
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | simp [S, det3, square4]
  · fin_cases i
    · right; change ⟪(!₂[1, 0, 0] : ℝ³), _⟫ < ⟪(!₂[0, 1, 1] : ℝ³), _⟫; norm_num [PiLp.inner_apply, Fin.sum_univ_three]
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; change ⟪(!₂[0, -1, -1] : ℝ³), _⟫ < ⟪(!₂[-1, 0, 0] : ℝ³), _⟫; norm_num [PiLp.inner_apply, Fin.sum_univ_three]

end LowerTips

end MinimalityExtra.TipGoesDown
