module

public import MinimalityExtra.PlaneView
public import MinimalityExtra.QuadOutline

/-!
# A lever for solids with a vertex of degree 5

* `locallyRupert_of_outline`: An outline with one hill, for any number of vertices and corners, from `HasOutline`.
* `not_two_peaks`: If the diagonal `a c` of a quadrilateral is in front of `b d`, then `b` and `d` are not both peaks.
* `lever`: In a quadrilateral outline of a solid that is not locally Rupert, the diagonal in front is above the other one.
* `near_edge`: One hill at a view next to the direction from `6` to a neighbor of `5`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology NNReal
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace MinimalityExtra.LeverPentagon

open Minimality.QuadOutline (turn flip area_ne area_cycle)

variable {n : ℕ} {x : Fin n → ℝ³} {u : ℝ³}

/-- The area of the triangle `i j k` on the screen. -/
noncomputable def S (x : Fin n → ℝ³) (u : ℝ³) (i j k : Fin n) : ℝ := det3 (x j - x i) (x k - x i) u

/-- The outline `r` is in counterclockwise order. -/
def Ccw (x : Fin n → ℝ³) (u : ℝ³) {k : ℕ} (r : Fin (k + 1) → Fin n) : Prop :=
  ∀ i j, j ≠ r i → j ≠ r (i + 1) → 0 < S x u (r i) (r (i + 1)) j

theorem S_cyc (i j k : Fin n) : S x u i j k = S x u j k i := (area_cycle _ _ _ _).symm

theorem S_neg (i j k : Fin n) : S x (-u) i j k = -S x u i j k := by
  simp only [S, det3, PiLp.neg_apply]; ring

/-- A cyclic induction. -/
theorem cyclic {k : ℕ} {P : Fin (k + 1) → Prop} (h0 : P 0) (h : ∀ i, P i → P (i + 1)) : ∀ i, P i := by
  intro i
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    have := h _ ih
    rwa [Fin.coeSucc_eq_succ] at this

theorem index_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin (k + 1)) : i ≠ i + 1 ∧ i ≠ i + 1 + 1 := by
  have h1 : (1 : Fin (k + 1)) ≠ 0 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
  have h2 : (1 + 1 : Fin (k + 1)) ≠ 0 := by
    simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < k + 1), Nat.mod_eq_of_lt (by omega : 1 + 1 < k + 1)]
  exact ⟨fun e => h1 (add_eq_left.1 e.symm), fun e => h2 (add_eq_left.1 (by rw [← add_assoc]; exact e.symm))⟩

theorem ccw_of_pos {k : ℕ} (hk : 2 ≤ k) {r : Fin (k + 1) → Fin n} (hr : Function.Injective r) (h : HasOutline x u r)
    (h0 : 0 < S x u (r 0) (r (0 + 1)) (r (0 + 1 + 1))) : Ccw x u r := by
  obtain ⟨hu, h⟩ := h
  have a1 := fun i : Fin (k + 1) => (index_ne hk i).1
  have a2 := fun i : Fin (k + 1) => (index_ne hk i).2
  have key : ∀ i, 0 < S x u (r i) (r (i + 1)) (r (i + 1 + 1)) → ∀ j, j ≠ r i → j ≠ r (i + 1) → 0 < S x u (r i) (r (i + 1)) j := by
    intro i hi j j1 j2
    obtain ⟨m, m1, m2, m3⟩ := h i
    exact flip m1 m2 (m3 j j1 j2) (turn m1 m2 (m3 _ (hr.ne (a2 i).symm) (hr.ne (a1 (i + 1)).symm)) hi)
  refine fun i => key i (cyclic (P := fun i => 0 < S x u (r i) (r (i + 1)) (r (i + 1 + 1))) h0 (fun i hi => ?_) i)
  obtain ⟨m, m1, m2, m3⟩ := h (i + 1)
  rw [S_cyc] at hi
  exact flip m1 m2 (m3 _ (hr.ne (a2 (i + 1)).symm) (hr.ne (a1 (i + 1 + 1)).symm)) (turn m1 m2 (m3 _ (hr.ne (a1 i)) (hr.ne (a2 i))) hi)

/-- The outline is in counterclockwise order, for `u` or for `-u`. -/
theorem ccw_or {k : ℕ} (hk : 2 ≤ k) {r : Fin (k + 1) → Fin n} (hr : Function.Injective r) (h : HasOutline x u r) : Ccw x u r ∨ Ccw x (-u) r := by
  have ne : S x u (r 0) (r (0 + 1)) (r (0 + 1 + 1)) ≠ 0 := by
    have a1 := (index_ne hk 0).1
    have a2 := (index_ne hk 0).2
    have a3 : (0 + 1 : Fin (k + 1)) ≠ 0 + 1 + 1 := fun e => a1 (add_right_cancel e)
    obtain ⟨m, m1, m2, m3⟩ := h.2 0
    obtain ⟨m', p1, p2, p3⟩ := h.2 (0 + 1)
    refine area_ne h.1 m1 m2 (m3 _ (hr.ne a2.symm) (hr.ne a3.symm)) p1 ?_
    have := p3 _ (hr.ne a1) (hr.ne a2)
    rw [← neg_sub, inner_neg_right]
    exact (neg_pos.2 this).ne'
  rcases lt_or_gt_of_ne ne with h0 | h0
  · refine .inr (ccw_of_pos hk hr ⟨neg_ne_zero.2 h.1, fun i => ?_⟩ (by rw [S_neg]; exact neg_pos.2 h0))
    obtain ⟨m, m1, m2⟩ := h.2 i
    exact ⟨m, by rw [inner_neg_right, m1, neg_zero], m2⟩
  · exact .inl (ccw_of_pos hk hr h h0)

/-- An outline with one hill: Only the neighbors `r p` and `r (p + 1)` may be peaks. -/
theorem locallyRupert_of_ccw {k : ℕ} (hk : 2 ≤ k) {r : Fin (k + 1) → Fin n} (hr : Function.Injective r) (h : Ccw x u r) (p : Fin (k + 1))
    (hp : ∀ i, i ≠ p → i ≠ p + 1 → ⟪x (r i), u⟫ < ⟪x (r (i - 1)), u⟫ ∨ ⟪x (r i), u⟫ < ⟪x (r (i + 1)), u⟫) : IsLocallyRupert (univ.image x) := by
  have inj : ∀ w, Ccw x w r → Function.Injective fun i => x (r i) := by
    intro w hw i j hij
    by_contra hne
    have hij : x (r i) = x (r j) := hij
    by_cases h1 : j = i + 1
    · subst h1
      have a2 := (index_ne hk i).2
      have := hw i (r (i + 1 + 1)) (hr.ne a2.symm) (hr.ne fun e => hne (by simpa using e))
      simp [S, hij, det3] at this
    · have := hw i (r j) (hr.ne (Ne.symm hne)) (hr.ne h1)
      simp [S, hij, det3] at this
  have side : ∀ w, Ccw x w r → ∀ i, ∀ v ∈ univ.image x, v ≠ x (r i) → v ≠ x (r (i + 1)) → 0 < det3 (x (r (i + 1)) - x (r i)) (v - x (r i)) w := by
    intro w hw i v hv v1 v2
    obtain ⟨j, -, rfl⟩ := mem_image.1 hv
    exact hw i j (fun e => v1 (e ▸ rfl)) fun e => v2 (e ▸ rfl)
  have mem : ∀ i, x (r i) ∈ univ.image x := fun i => mem_image_of_mem _ (mem_univ _)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i, c < ⟪u, x (r i)⟫ := by
    obtain ⟨c, hc⟩ := (Set.finite_range fun i => ⟪u, x (r i)⟫).bddBelow
    exact ⟨c - 1, fun i => by linarith [hc ⟨i, rfl⟩]⟩
  refine planeViewIsLocallyRupert _ u c (k + 1) inferInstance (fun i => x (r i)) (by omega) (inj u h) mem (side u h) ?_ ⟨p, (hc p).le, fun i _ i1 i2 => ?_⟩
    ⟨p, fun i hi => absurd hi (hc i).not_gt⟩
  · have : (univ.filter fun i : ZMod (k + 1) => ⟪u, x (r i)⟫ = c) = ∅ := filter_eq_empty_iff.2 fun i _ => (hc i).ne'
    exact (card_eq_zero.2 this).le.trans (by omega)
  · simp only [real_inner_comm _ u]; exact hp i i1 i2

theorem locallyRupert_of_outline {k : ℕ} (hk : 2 ≤ k) {r : Fin (k + 1) → Fin n} (hr : Function.Injective r) (h : HasOutline x u r) (p : Fin (k + 1))
    (hp : ∀ i, i ≠ p → i ≠ p + 1 → ⟪x (r i), u⟫ < ⟪x (r (i - 1)), u⟫ ∨ ⟪x (r i), u⟫ < ⟪x (r (i + 1)), u⟫) : IsLocallyRupert (univ.image x) := by
  rcases ccw_or hk hr h with hw | hw
  · exact locallyRupert_of_ccw hk hr hw p hp
  · -- the same outline in the other direction
    refine locallyRupert_of_ccw (u := u) hk (r := fun i => r (-i)) (hr.comp neg_injective) (fun i j j1 j2 => ?_) (-(p + 1)) fun i i1 i2 => ?_
    · have := hw (-(i + 1)) j j2 (by rwa [show -(i + 1) + 1 = -i by abel])
      rw [S_neg, show -(i + 1) + 1 = -i by abel] at this
      have e : S x u (r (-i)) (r (-(i + 1))) j = -S x u (r (-(i + 1))) (r (-i)) j := by simp only [S, det3, PiLp.sub_apply]; ring
      show 0 < S x u (r (-i)) (r (-(i + 1))) j
      rw [e]; exact this
    · have := hp (-i) (fun e => i2 (by rw [← e]; abel)) (fun e => i1 (by rw [← e, neg_neg]))
      rw [show -i - 1 = -(i + 1) by abel, show -i + 1 = -(i - 1) by abel] at this
      exact this.symm

/-! ### The chord in front -/

theorem cramer4 (a b c u : ℝ³) : det3 a b u • c + det3 b c u • a + det3 c a u • b = det3 a b c • u := by
  ext i; fin_cases i <;> simp [det3] <;> ring

/-- The corners `a b c d` form a quadrilateral. The plane through `a` and `c` with the normal `m` is not behind any of them. So the diagonal `a c` is in front of `b d`, and
`b` and `d` are not both peaks. -/
theorem not_two_peaks {a b c d m u : ℝ³} {s : ℝ} (h1 : 0 < s * det3 (b - a) (c - a) u) (h2 : 0 < s * det3 (c - a) (d - a) u)
    (h3 : 0 < s * det3 (b - a) (d - a) u) (h4 : 0 < s * det3 (c - b) (d - b) u) (mu : 0 < ⟪m, u⟫) (mc : ⟪m, c - a⟫ = 0) (mb : ⟪m, b - a⟫ ≤ 0)
    (md : ⟪m, d - a⟫ ≤ 0) (ms : ⟪m, b - a⟫ < 0 ∨ ⟪m, d - a⟫ < 0) (ba : ⟪a, u⟫ ≤ ⟪b, u⟫) (bc : ⟪c, u⟫ ≤ ⟪b, u⟫) (da : ⟪a, u⟫ ≤ ⟪d, u⟫)
    (dc : ⟪c, u⟫ ≤ ⟪d, u⟫) : False := by
  have R := cramer4 (b - a) (c - a) (d - a) u
  have e3 : det3 (d - a) (b - a) u = -det3 (b - a) (d - a) u := by simp only [det3]; ring
  have e4 : det3 (c - b) (d - b) u = det3 (b - a) (c - a) u + det3 (c - a) (d - a) u - det3 (b - a) (d - a) u := by
    simp only [det3, PiLp.sub_apply]; ring
  rw [e3] at R
  rw [e4] at h4
  have Rm := congrArg (fun z => ⟪m, z⟫) R
  have Ru := congrArg (fun z => ⟪u, z⟫) R
  simp only [inner_add_right, real_inner_smul_right, mc] at Rm Ru
  generalize det3 (b - a) (c - a) (d - a) = D at *
  generalize det3 (b - a) (c - a) u = p at *
  generalize det3 (c - a) (d - a) u = q at *
  generalize det3 (b - a) (d - a) u = t at *
  have hD : s * D < 0 := by
    have : s * p * ⟪m, d - a⟫ + s * q * ⟪m, b - a⟫ = s * D * ⟪m, u⟫ := by linear_combination s * Rm
    by_contra h0
    have h5 := mul_nonneg (not_lt.1 h0) mu.le
    rcases ms with h | h
    · linarith [mul_neg_of_pos_of_neg h2 h, mul_nonpos_of_nonneg_of_nonpos h1.le md]
    · linarith [mul_neg_of_pos_of_neg h1 h, mul_nonpos_of_nonneg_of_nonpos h2.le mb]
  have uu : 0 ≤ ⟪u, u⟫ := real_inner_self_nonneg
  have u0 : 0 < ⟪u, u⟫ := real_inner_self_pos.2 (by rintro rfl; simp at mu)
  have i : ∀ z, ⟪u, z - a⟫ = ⟪z, u⟫ - ⟪a, u⟫ := fun z => by rw [real_inner_comm, inner_sub_left]
  rw [i, i, i] at Ru
  have e : s * p * (⟪d, u⟫ - ⟪a, u⟫) + s * q * (⟪b, u⟫ - ⟪a, u⟫) - s * t * (⟪c, u⟫ - ⟪a, u⟫) = s * D * ⟪u, u⟫ := by linear_combination s * Ru
  have e5 := mul_neg_of_neg_of_pos hD u0
  rcases le_total ⟪c, u⟫ ⟪a, u⟫ with h | h
  · linarith [mul_nonneg h1.le (sub_nonneg.2 da), mul_nonneg h2.le (sub_nonneg.2 ba), mul_nonneg h3.le (sub_nonneg.2 h)]
  · linarith only [e, e5, mul_nonneg h1.le (sub_nonneg.2 dc), mul_nonneg h2.le (sub_nonneg.2 bc), mul_nonneg h4.le (sub_nonneg.2 h)]

theorem fin5 {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2, h3, h4]

/-- All triangles of the outline have the same orientation. -/
theorem signs {r : Fin 5 → Fin n} (hr : Function.Injective r) (h : HasOutline x u r) :
    ∃ s : ℝ, ∀ i j k : Fin 5, i < j → j < k → 0 < s * S x u (r i) (r j) (r k) := by
  have go : ∀ w, Ccw x w r → ∀ i j k : Fin 5, i < j → j < k → 0 < S x w (r i) (r j) (r k) := by
    intro w hw i j k h1 h2
    have t := (by decide : ∀ i j k : Fin 5, i < j → j < k → (j = i + 1 ∧ k ≠ i ∧ k ≠ i + 1) ∨ (k = j + 1 ∧ i ≠ j ∧ i ≠ j + 1) ∨ (i = k + 1 ∧ j ≠ k ∧ j ≠ k + 1)) i j k h1 h2
    rcases t with ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩
    · exact hw _ _ (hr.ne a) (hr.ne b)
    · rw [S_cyc]; exact hw _ _ (hr.ne a) (hr.ne b)
    · rw [← S_cyc]; exact hw _ _ (hr.ne a) (hr.ne b)
  rcases ccw_or (by decide) hr h with hw | hw
  · exact ⟨1, fun i j k h1 h2 => by rw [one_mul]; exact go u hw i j k h1 h2⟩
  · refine ⟨-1, fun i j k h1 h2 => ?_⟩
    have := go _ hw i j k h1 h2
    rw [S_neg] at this
    linarith

theorem _root_.MinimalityExtra.pentagonWithATriangleInFrontIsLocallyRupert : PentagonWithATriangleInFrontIsLocallyRupert := by
  intro n x u r hr ho m mu m2 m3 m1 m4 h hc
  obtain ⟨s, hs⟩ := signs hr ho
  have R := fun p hp => locallyRupert_of_outline (by decide) hr ho p hp
  have q013 := hs 0 1 3 (by decide) (by decide)
  have q012 := hs 0 1 2 (by decide) (by decide)
  have q014 := hs 0 1 4 (by decide) (by decide)
  have q023 := hs 0 2 3 (by decide) (by decide)
  have q024 := hs 0 2 4 (by decide) (by decide)
  have q034 := hs 0 3 4 (by decide) (by decide)
  have q123 := hs 1 2 3 (by decide) (by decide)
  have q124 := hs 1 2 4 (by decide) (by decide)
  have q134 := hs 1 3 4 (by decide) (by decide)
  have q234 := hs 2 3 4 (by decide) (by decide)
  have N1 : h 0 ≤ h 2 → h 3 ≤ h 2 → h 0 ≤ h 4 → h 3 ≤ h 4 → False := not_two_peaks q023 q034 q024 q234 mu m3 m2.le m4.le (.inr m4)
  have N2 : h 0 ≤ h 1 → h 2 ≤ h 1 → h 0 ≤ h 3 → h 2 ≤ h 3 → False := not_two_peaks q012 q023 q013 q123 mu m2 m1.le m3.le (.inl m1)
  have N3 : h 0 ≤ h 1 → h 3 ≤ h 1 → h 0 ≤ h 4 → h 3 ≤ h 4 → False := not_two_peaks q013 q034 q014 q134 mu m3 m1.le m4.le (.inl m1)
  have N4 : h 0 ≤ h 1 → h 2 ≤ h 1 → h 0 ≤ h 4 → h 2 ≤ h 4 → False := not_two_peaks q012 q024 q014 q124 mu m2 m1.le m4.le (.inl m1)
  -- it is enough that three corners have a higher neighbor
  have T0 : (h 2 < h 1 ∨ h 2 < h 3) → (h 3 < h 2 ∨ h 3 < h 4) → (h 4 < h 3 ∨ h 4 < h 0) → IsLocallyRupert (univ.image x) := fun a b c =>
    R 0 (fin5 (fun h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ _ => a) (fun _ _ => b) fun _ _ => c)
  have T1 : (h 0 < h 4 ∨ h 0 < h 1) → (h 3 < h 2 ∨ h 3 < h 4) → (h 4 < h 3 ∨ h 4 < h 0) → IsLocallyRupert (univ.image x) := fun a b c =>
    R 1 (fin5 (fun _ _ => a) (fun h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ _ => b) fun _ _ => c)
  have T2 : (h 0 < h 4 ∨ h 0 < h 1) → (h 1 < h 0 ∨ h 1 < h 2) → (h 4 < h 3 ∨ h 4 < h 0) → IsLocallyRupert (univ.image x) := fun a b c =>
    R 2 (fin5 (fun _ _ => a) (fun _ _ => b) (fun h => absurd rfl h) (fun _ h => absurd rfl h) fun _ _ => c)
  have T3 : (h 0 < h 4 ∨ h 0 < h 1) → (h 1 < h 0 ∨ h 1 < h 2) → (h 2 < h 1 ∨ h 2 < h 3) → IsLocallyRupert (univ.image x) := fun a b c =>
    R 3 (fin5 (fun _ _ => a) (fun _ _ => b) (fun _ _ => c) (fun h => absurd rfl h) fun _ h => absurd rfl h)
  have T4 : (h 1 < h 0 ∨ h 1 < h 2) → (h 2 < h 1 ∨ h 2 < h 3) → (h 3 < h 2 ∨ h 3 < h 4) → IsLocallyRupert (univ.image x) := fun a b c =>
    R 4 (fin5 (fun _ h => absurd rfl h) (fun _ _ => a) (fun _ _ => b) (fun _ _ => c) fun h => absurd rfl h)
  clear_value h
  clear hs R q013 q012 q014 q023 q024 q034 q123 q124 q134 q234
  by_contra hL
  rcases hc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · by_cases p : h 2 < h 3
    · exact hL (T3 (.inr a) (.inr b) (.inr p))
    · refine hL (T2 (.inr a) (.inr b) ?_)
      by_contra q; push Not at q p
      exact N1 (a.trans b).le p q.2 q.1
  · by_cases p : h 3 < h 2
    · exact hL (T1 (.inl a) (.inl p) (.inl b))
    · refine hL (T2 (.inl a) ?_ (.inl b))
      by_contra q; push Not at q p
      exact N2 q.1 q.2 (a.trans b).le p
  · by_cases p : h 1 < h 0
    · exact hL (T4 (.inl p) (.inl b) (.inl a))
    · refine hL (T0 (.inl b) (.inl a) ?_)
      by_contra q; push Not at q p
      exact N3 p (a.trans b).le q.2 q.1
  · by_cases p : h 4 < h 0
    · exact hL (T0 (.inr a) (.inr b) (.inr p))
    · refine hL (T4 ?_ (.inr a) (.inr b))
      by_contra q; push Not at q p
      exact N4 q.1 q.2 p (a.trans b).le

/-! ### The lever -/

/-- From one face of the fan to the next: The triangles `p b c` and `p c d` have the same orientation on the screen, so both are visible. -/
theorem next_visible {p b c d m m' u : ℝ³} {s : ℝ} (h1 : 0 < s * det3 (b - p) (c - p) u) (h2 : 0 < s * det3 (c - p) (d - p) u) (hm : 0 < ⟪m, u⟫)
    (mc : ⟪m, c - p⟫ = 0) (md : ⟪m, d - p⟫ = 0) (mb : ⟪m, b - p⟫ < 0) (nb : ⟪m', b - p⟫ = 0) (nc : ⟪m', c - p⟫ = 0) (nd : ⟪m', d - p⟫ < 0) :
    0 < ⟪m', u⟫ := by
  have R := cramer4 (b - p) (c - p) (d - p) u
  have Rm := congrArg (fun z => ⟪m, z⟫) R
  have Rn := congrArg (fun z => ⟪m', z⟫) R
  simp only [inner_add_right, real_inner_smul_right, mc, md, nb, nc, mul_zero, zero_add, add_zero] at Rm Rn
  have k1 : s * det3 (b - p) (c - p) (d - p) * ⟪m, u⟫ < 0 := by
    have := mul_neg_of_pos_of_neg h2 mb
    linear_combination this - s * Rm
  have k2 : s * det3 (b - p) (c - p) (d - p) * ⟪m', u⟫ < 0 := by
    have := mul_neg_of_pos_of_neg h1 nd
    linear_combination this - s * Rn
  have k3 := neg_of_mul_neg_left k1 hm.le
  by_contra h0
  linarith [mul_nonneg_of_nonpos_of_nonpos k3.le (not_lt.1 h0)]

/-- A view from a point of the segment `56` to a point of the segment `l r`, with the outline `l 5 r 6`. -/
theorem lever {x : Fin 7 → ℝ³} (hx : Function.Injective x) (hL : ¬ IsLocallyRupert (univ.image x)) {u y z : ℝ³} {l r : Fin 7}
    (hi : Function.Injective ![l, 5, r, 6]) (ho : HasOutline x u ![l, 5, r, 6]) (hy : y ∈ segment ℝ (x l) (x r)) (hz : z ∈ segment ℝ (x 5) (x 6))
    (e : u = y - z) : 0 ≤ ⟪u, x l - x 6⟫ ∧ 0 ≤ ⟪u, x r - x 6⟫ := by
  have i : ∀ a b : ℝ³, ⟪u, a - b⟫ = ⟪a, u⟫ - ⟪b, u⟫ := fun a b => by rw [real_inner_comm, inner_sub_left]
  have h := quadrilateralOutlineAlternates x u _ hx hi ho hL
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, max_le_iff, le_min_iff] at h
  rcases h with ⟨⟨a1, a2⟩, a3, a4⟩ | ⟨⟨a1, a2⟩, a3, a4⟩
  · rw [i, i]; constructor <;> linarith
  · exfalso
    obtain ⟨p, q, p0, q0, pq, rfl⟩ := hy
    obtain ⟨p', q', p0', q0', pq', rfl⟩ := hz
    have pos := real_inner_self_pos.2 ho.1
    nth_rewrite 1 [e] at pos
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at pos
    set M := max ⟪x l, u⟫ ⟪x r, u⟫
    have b1 : ⟪x l, u⟫ ≤ M := le_max_left _ _
    have b2 : ⟪x r, u⟫ ≤ M := le_max_right _ _
    have b3 : M ≤ ⟪x 5, u⟫ := max_le (by linarith) (by linarith)
    have b4 : M ≤ ⟪x 6, u⟫ := max_le (by linarith) (by linarith)
    have : p * ⟪x l, u⟫ + q * ⟪x r, u⟫ ≤ M := by
      calc _ ≤ p * M + q * M := add_le_add (mul_le_mul_of_nonneg_left b1 p0) (mul_le_mul_of_nonneg_left b2 q0)
        _ = M := by rw [← add_mul, pq, one_mul]
    have : M ≤ p' * ⟪x 5, u⟫ + q' * ⟪x 6, u⟫ := by
      calc M = p' * M + q' * M := by rw [← add_mul, pq', one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left b3 p0') (mul_le_mul_of_nonneg_left b4 q0')
    linarith

theorem nonneg_of_span {Q : Set ℝ³} {e : ℝ³} (h : ∀ u ∈ Q, 0 ≤ ⟪u, e⟫) {d : ℝ³} (hd : d ∈ closure (Submodule.span ℝ≥0 Q : Set ℝ³)) : 0 ≤ ⟪d, e⟫ := by
  have cl : IsClosed {d : ℝ³ | 0 ≤ ⟪d, e⟫} := isClosed_le continuous_const (by fun_prop)
  refine closure_minimal (fun d hd => ?_) cl hd
  induction hd using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero => simp
  | add a b _ _ ha hb =>
    have ha : 0 ≤ ⟪a, e⟫ := ha
    have hb : 0 ≤ ⟪b, e⟫ := hb
    show 0 ≤ ⟪a + b, e⟫
    rw [inner_add_left]; exact add_nonneg ha hb
  | smul t a _ ha =>
    have ha : 0 ≤ ⟪a, e⟫ := ha
    show 0 ≤ ⟪(t : ℝ) • a, e⟫
    rw [real_inner_smul_left]; exact mul_nonneg t.2 ha

theorem ofFace {x : Fin 7 → ℝ³} {t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x t n) {i : Fin 7} (hi : i ∈ t) (j : Fin 7) :
    (j ∈ t → ⟪n, x j - x i⟫ = 0) ∧ (j ∉ t → ⟪n, x j - x i⟫ < 0) := by
  rw [inner_sub_right]
  exact ⟨fun hj => sub_eq_zero.2 ((h i hi j).1 hj), fun hj => sub_neg.2 ((h i hi j).2 hj)⟩

/-- A view near `x c - x 6` with the outline `5 a b c' d`: The triangle `5 b c'` is visible. -/
theorem visible {x : Fin 7 → ℝ³} {w n1 n2 n3 : ℝ³} {a b c d q : Fin 7} (hi : Function.Injective ![5, a, b, c, d]) (h6 : 6 ∉ ({5, a, b, c, d} : Finset (Fin 7)))
    (f1 : IsOuterNormal x {a, b, 5} n1) (f2 : IsOuterNormal x {b, c, 5} n2) (f3 : IsOuterNormal x {c, d, 5} n3) (ho : HasOutline x w ![5, a, b, c, d])
    (hq : q = a ∨ q = b ∨ q = c ∨ q = d) (v1 : 0 < ⟪n1, x q - x 6⟫ → 0 < ⟪n1, w⟫) (v2 : 0 < ⟪n2, x q - x 6⟫ → 0 < ⟪n2, w⟫)
    (v3 : 0 < ⟪n3, x q - x 6⟫ → 0 < ⟪n3, w⟫) : 0 < ⟪n2, w⟫ := by
  obtain ⟨s, hs⟩ := signs hi ho
  have ne : ∀ i j : Fin 5, i ≠ j → (![5, a, b, c, d] : Fin 5 → Fin 7) i ≠ (![5, a, b, c, d] : Fin 5 → Fin 7) j := fun i j h => hi.ne h
  have n01 : 5 ≠ a := ne 0 1 (by decide)
  have n02 : 5 ≠ b := ne 0 2 (by decide)
  have n03 : 5 ≠ c := ne 0 3 (by decide)
  have n04 : 5 ≠ d := ne 0 4 (by decide)
  have n12 : a ≠ b := ne 1 2 (by decide)
  have n13 : a ≠ c := ne 1 3 (by decide)
  have n14 : a ≠ d := ne 1 4 (by decide)
  have n23 : b ≠ c := ne 2 3 (by decide)
  have n24 : b ≠ d := ne 2 4 (by decide)
  have n34 : c ≠ d := ne 3 4 (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h6
  obtain ⟨-, h61, h62, h63, h64⟩ := h6
  have p : ∀ {t : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal x t n → q ∈ t → 6 ∉ t → 0 < ⟪n, x q - x 6⟫ := fun hf h1 h2 => by
    have := (ofFace hf h1 6).2 h2
    rw [← neg_sub, inner_neg_right]; linarith
  have m5 : ∀ i j : Fin 7, (5 : Fin 7) ∈ ({i, j, 5} : Finset (Fin 7)) := by decide
  rcases hq with rfl | rfl | rfl | rfl
  · have k := v1 (p f1 (by simp) (by simp [h61, h62]))
    refine next_visible (p := x 5) (b := x c) (c := x b) (d := x q) (m := n1) (s := -s) ?_ ?_ k
      ((ofFace f1 (m5 _ _) b).1 (by simp)) ((ofFace f1 (m5 _ _) q).1 (by simp)) ((ofFace f1 (m5 _ _) c).2 (by simp [n13.symm, n23.symm, n03.symm]))
      ((ofFace f2 (m5 _ _) c).1 (by simp)) ((ofFace f2 (m5 _ _) b).1 (by simp)) ((ofFace f2 (m5 _ _) q).2 (by simp [n12, n13, n01.symm]))
    · have := hs 0 2 3 (by decide) (by decide)
      exact lt_of_lt_of_eq this (by simp only [S, det3]; simp; ring)
    · have := hs 0 1 2 (by decide) (by decide)
      exact lt_of_lt_of_eq this (by simp only [S, det3]; simp; ring)
  · exact v2 (p f2 (by simp) (by simp [h62, h63]))
  · exact v2 (p f2 (by simp) (by simp [h62, h63]))
  · have k := v3 (p f3 (by simp) (by simp [h63, h64]))
    exact next_visible (p := x 5) (b := x b) (c := x c) (d := x q) (m := n3) (hs 0 2 3 (by decide) (by decide)) (hs 0 3 4 (by decide) (by decide)) k
      ((ofFace f3 (m5 _ _) c).1 (by simp)) ((ofFace f3 (m5 _ _) q).1 (by simp)) ((ofFace f3 (m5 _ _) b).2 (by simp [n23, n24, n02.symm]))
      ((ofFace f2 (m5 _ _) b).1 (by simp)) ((ofFace f2 (m5 _ _) c).1 (by simp)) ((ofFace f2 (m5 _ _) q).2 (by simp [n24.symm, n34.symm, n04.symm]))

/-- One hill near the view along `x q - x 6`. -/
theorem near_edge {x : Fin 7 → ℝ³} {n1 n2 n3 : ℝ³} {a b c d q : Fin 7} (hi : Function.Injective ![5, a, b, c, d]) (h6 : 6 ∉ ({5, a, b, c, d} : Finset (Fin 7)))
    (f1 : IsOuterNormal x {a, b, 5} n1) (f2 : IsOuterNormal x {b, c, 5} n2) (f3 : IsOuterNormal x {c, d, 5} n3) (hq : q = a ∨ q = b ∨ q = c ∨ q = d)
    (he : x q - x 6 ∈ closure {w | HasOutline x w ![5, a, b, c, d]})
    (hc : 0 < ⟪x a - x 5, x q - x 6⟫ ∧ 0 < ⟪x b - x a, x q - x 6⟫ ∨ 0 < ⟪x d - x 5, x q - x 6⟫ ∧ 0 < ⟪x c - x d, x q - x 6⟫ ∨
      0 < ⟪x b - x c, x q - x 6⟫ ∧ 0 < ⟪x a - x b, x q - x 6⟫ ∨ 0 < ⟪x c - x b, x q - x 6⟫ ∧ 0 < ⟪x d - x c, x q - x 6⟫) :
    IsLocallyRupert (univ.image x) := by
  have vis : ∀ n : ℝ³, ∀ᶠ w in 𝓝 (x q - x 6), 0 < ⟪n, x q - x 6⟫ → 0 < ⟪n, w⟫ := by
    intro n
    by_cases h : 0 < ⟪n, x q - x 6⟫
    · have : Continuous fun w => ⟪n, w⟫ := by fun_prop
      filter_upwards [this.continuousAt.eventually_const_lt h] with w hw _ using hw
    · exact .of_forall fun w h' => absurd h' h
  obtain ⟨w, ho, v1, v2, v3, k1, k2, k3, k4, k5, k6, k7, k8⟩ := ((mem_closure_iff_frequently.1 he).and_eventually ((vis n1).and ((vis n2).and ((vis n3).and
    ((vis (x a - x 5)).and ((vis (x b - x a)).and ((vis (x d - x 5)).and ((vis (x c - x d)).and ((vis (x b - x c)).and ((vis (x a - x b)).and
      ((vis (x c - x b)).and (vis (x d - x c))))))))))))).exists
  have n0 := visible hi h6 f1 f2 f3 ho hq v1 v2 v3
  have ne : ∀ i j : Fin 5, i ≠ j → (![5, a, b, c, d] : Fin 5 → Fin 7) i ≠ (![5, a, b, c, d] : Fin 5 → Fin 7) j := fun i j h => hi.ne h
  have m5 : (5 : Fin 7) ∈ ({b, c, 5} : Finset (Fin 7)) := by simp
  have n10 : a ≠ 5 := ne 1 0 (by decide)
  have n12 : a ≠ b := ne 1 2 (by decide)
  have n13 : a ≠ c := ne 1 3 (by decide)
  have n40 : d ≠ 5 := ne 4 0 (by decide)
  have n42 : d ≠ b := ne 4 2 (by decide)
  have n43 : d ≠ c := ne 4 3 (by decide)
  have lt : ∀ i j : Fin 7, (0 < ⟪x i - x j, x q - x 6⟫ → 0 < ⟪x i - x j, w⟫) → 0 < ⟪x i - x j, x q - x 6⟫ → ⟪x j, w⟫ < ⟪x i, w⟫ := fun i j h h' => by
    have := h h'
    rwa [inner_sub_left, sub_pos] at this
  refine pentagonWithATriangleInFrontIsLocallyRupert 7 x w _ hi ho n2 n0 ((ofFace f2 m5 b).1 (by simp)) ((ofFace f2 m5 c).1 (by simp))
    ((ofFace f2 m5 a).2 (by simp [n10, n12, n13])) ((ofFace f2 m5 d).2 (by simp [n40, n42, n43])) ?_
  rcases hc with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
  · exact .inl ⟨lt _ _ k1 p, lt _ _ k2 q⟩
  · exact .inr (.inl ⟨lt _ _ k3 p, lt _ _ k4 q⟩)
  · exact .inr (.inr (.inl ⟨lt _ _ k5 p, lt _ _ k6 q⟩))
  · exact .inr (.inr (.inr ⟨lt _ _ k7 p, lt _ _ k8 q⟩))

theorem _root_.MinimalityExtra.leverAtAVertexIsLocallyRupert : LeverAtAVertexIsLocallyRupert := by
  intro x hx v hF c m hcm e he Q above hc
  by_contra hL
  have hQ : ∀ u ∈ Q, 0 ≤ ⟪u, e⟫ := by
    rintro u ⟨k, hk, ho, y, hy, z, hz, rfl⟩
    have := lever hx hL ((by decide : ∀ k : Fin 5, Function.Injective ![Fin.castAdd 2 (k - 1), 5, Fin.castAdd 2 (k + 1), (6 : Fin 7)]) k) ho hy hz rfl
    rcases hk with rfl | rfl
    · rw [sub_add_cancel] at this; exact this.2
    · rw [add_sub_cancel_right] at this; exact this.1
  have e0 : 0 < ⟪e, e⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne ((by decide : ∀ c : Fin 5, Fin.castAdd 2 c ≠ (6 : Fin 7)) c)))
  have up : ∀ {i j}, above i j → 0 < ⟪x i - x j, e⟫ := by
    rintro i j ⟨a, ha, h⟩
    have h1 := nonneg_of_span hQ h
    rw [inner_sub_left, real_inner_smul_left] at h1
    linarith [mul_pos ha e0]
  have hr := (by decide : ∀ m : Fin 5, Function.Injective ![(5 : Fin 7), Fin.castAdd 2 (m + 1), Fin.castAdd 2 (m + 2), Fin.castAdd 2 (m + 3), Fin.castAdd 2 (m + 4)]) m
  have h6 := (by decide : ∀ m : Fin 5, (6 : Fin 7) ∉ ({5, Fin.castAdd 2 (m + 1), Fin.castAdd 2 (m + 2), Fin.castAdd 2 (m + 3), Fin.castAdd 2 (m + 4)} : Finset (Fin 7))) m
  have hq := (by decide : ∀ c m : Fin 5, m ≠ c → (Fin.castAdd 2 c : Fin 7) = Fin.castAdd 2 (m + 1) ∨ (Fin.castAdd 2 c : Fin 7) = Fin.castAdd 2 (m + 2) ∨
    (Fin.castAdd 2 c : Fin 7) = Fin.castAdd 2 (m + 3) ∨ (Fin.castAdd 2 c : Fin 7) = Fin.castAdd 2 (m + 4)) c m hcm
  obtain ⟨n1, f1⟩ := hF (m + 1)
  obtain ⟨n2, f2⟩ := hF (m + 2)
  obtain ⟨n3, f3⟩ := hF (m + 3)
  rw [(by decide : ∀ m : Fin 5, m + 1 + 1 = m + 2) m] at f1
  rw [(by decide : ∀ m : Fin 5, m + 2 + 1 = m + 3) m] at f2
  rw [(by decide : ∀ m : Fin 5, m + 3 + 1 = m + 4) m] at f3
  refine hL (near_edge hr h6 f1 f2 f3 hq he ?_)
  exact hc.imp (fun h => ⟨up h.1, up h.2⟩) (Or.imp (fun h => ⟨up h.1, up h.2⟩) (Or.imp (fun h => ⟨up h.1, up h.2⟩) fun h => ⟨up h.1, up h.2⟩))

end MinimalityExtra.LeverPentagon
