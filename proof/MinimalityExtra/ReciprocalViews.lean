module

public import MinimalityExtra
public import MinimalityExtra.LeverAlongAnEdge
public import MinimalityExtra.PentagonOutline
public import MinimalityExtra.CoveringPair
public import MinimalityExtra.ContactMirror

/-!
# Two views that talk back to each other

Proofs of `ViewsWithoutMetricAreLocallyRupert`, `ReciprocalViewsAreLocallyRupert` and `MiddlePairIsLocallyRupert`.

- `RisesInView.pos`: In a quadrilateral outline of a solid that is not locally Rupert, every point of the diagonal in front is higher than every point of the other one. If two points had the same height, a
  small tilt of the view would put the wrong one above.
- `trace_nonpos`: The trace of a quadratic form that is nowhere positive.
- `equator`: The outline of a capped octahedron in the views of the middle pair. Each side is the common edge of a visible and a hidden face.
- `diagonals`: Where the diagonals cross, and which one is in front.
- `cyclic_isLocallyRupert`: An example.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace ReciprocalViews

open LeverPentagon (S Ccw ccw_or locallyRupert_of_ccw S_neg)
open LeverAlongAnEdge (inner_le_of_segment le_inner_of_segment)

variable {n : ℕ} {x : Fin n → ℝ³} {u : ℝ³}

/-! ### The diagonal in front is higher -/

/-- One of the diagonals `a c` and `b d` is above the other one in the view `w`. -/
def Apart (a b c d w : ℝ³) : Prop :=
  max ⟪b, w⟫ ⟪d, w⟫ ≤ min ⟪a, w⟫ ⟪c, w⟫ ∨ max ⟪a, w⟫ ⟪c, w⟫ ≤ min ⟪b, w⟫ ⟪d, w⟫

theorem Apart.swap {a b c d w : ℝ³} (h : Apart a b c d w) : Apart b a d c w := Or.symm h

theorem Apart.neg {a b c d w : ℝ³} (h : Apart a b c d (-w)) : Apart a b c d w := by
  simp only [Apart, inner_neg_right, max_le_iff, le_min_iff, neg_le_neg_iff] at h ⊢
  tauto

theorem fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2, h3]

theorem apart_of_ccw {r : Fin 4 → Fin n} (hr : Function.Injective r) (h : Ccw x u r) (hL : ¬ IsLocallyRupert (univ.image x)) :
    Apart (x (r 0)) (x (r 1)) (x (r 2)) (x (r 3)) u := by
  by_contra k
  have R := fun p hp => hL (locallyRupert_of_ccw (by decide) hr h p hp)
  simp only [Apart, max_le_iff, le_min_iff, not_or, not_and_or, not_le] at k
  have k1 : (⟪x (r 0), u⟫ < ⟪x (r 3), u⟫ ∨ ⟪x (r 0), u⟫ < ⟪x (r 1), u⟫) ∨ (⟪x (r 2), u⟫ < ⟪x (r 1), u⟫ ∨ ⟪x (r 2), u⟫ < ⟪x (r 3), u⟫) := by tauto
  have k2 : (⟪x (r 1), u⟫ < ⟪x (r 0), u⟫ ∨ ⟪x (r 1), u⟫ < ⟪x (r 2), u⟫) ∨ (⟪x (r 3), u⟫ < ⟪x (r 2), u⟫ ∨ ⟪x (r 3), u⟫ < ⟪x (r 0), u⟫) := by tauto
  rcases k1 with e | e <;> rcases k2 with o | o
  · exact R 2 (fin4 (fun _ _ => e) (fun _ _ => o) (fun h => absurd rfl h) fun _ h => absurd rfl h)
  · exact R 1 (fin4 (fun _ _ => e) (fun h => absurd rfl h) (fun _ h => absurd rfl h) fun _ _ => o)
  · exact R 3 (fin4 (fun _ h => absurd rfl h) (fun _ _ => o) (fun _ _ => e) fun h => absurd rfl h)
  · exact R 0 (fin4 (fun h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ _ => e) fun _ _ => o)

theorem eventually_ccw {r : Fin 4 → Fin n} (h : Ccw x u r) : ∀ᶠ w in 𝓝 u, Ccw x w r := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases h1 : j = r i
  · exact .of_forall fun _ h => absurd h1 h
  by_cases h2 : j = r (i + 1)
  · exact .of_forall fun _ _ h => absurd h2 h
  have c : Continuous fun w => S x w (r i) (r (i + 1)) j := by unfold S det3; fun_prop
  exact (c.continuousAt.eventually_const_lt (h i j h1 h2)).mono fun _ h _ _ => h

theorem eventually_apart {r : Fin 4 → Fin n} (hr : Function.Injective r) (h : HasOutline x u r) (hL : ¬ IsLocallyRupert (univ.image x)) :
    ∀ᶠ w in 𝓝 u, Apart (x (r 0)) (x (r 1)) (x (r 2)) (x (r 3)) w := by
  rcases ccw_or (by decide) hr h with k | k
  · exact (eventually_ccw k).mono fun w hw => apart_of_ccw hr hw hL
  · exact ((continuous_neg.tendsto u).eventually (eventually_ccw k)).mono fun w hw => (apart_of_ccw hr hw hL).neg

/-- A mean with positive weights of two numbers that are at most `M` is `M` only if both are `M`. -/
theorem eq_of_openSegment {a b y w : ℝ³} {M : ℝ} (hy : y ∈ openSegment ℝ a b) (ha : ⟪a, w⟫ ≤ M) (hb : ⟪b, w⟫ ≤ M) (h : M ≤ ⟪y, w⟫) :
    ⟪a, w⟫ = M ∧ ⟪b, w⟫ = M := by
  obtain ⟨p, q, p0, q0, pq, rfl⟩ := hy
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h
  obtain rfl : p = 1 - q := by linarith
  have h1 := mul_nonneg p0.le (sub_nonneg.2 ha)
  have h2 := mul_nonneg q0.le (sub_nonneg.2 hb)
  constructor
  · have : (1 - q) * (M - ⟪a, w⟫) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left p0.ne']
  · have : q * (M - ⟪b, w⟫) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left q0.ne']

/-- **The diagonal in front is higher**, with all its points. The diagonal `a c` passes in front of `b d`, or meets it. -/
theorem front_higher {a b c d y z p q : ℝ³} {t : ℝ} (hu : u ≠ 0) (h : ∀ᶠ w in 𝓝 u, Apart a b c d w) (hy : y ∈ openSegment ℝ a c) (hz : z ∈ openSegment ℝ b d)
    (ht : 0 ≤ t) (e : y - z = t • u) (hp : p ∈ segment ℝ a c) (hq : q ∈ segment ℝ b d) (pq : p - q ≠ 0) : 0 < ⟪p - q, u⟫ := by
  by_contra k
  -- tilt the view, so that `q` is above `p`
  have c1 : Tendsto (fun ε : ℝ => u - ε • (p - q)) (𝓝[>] 0) (𝓝 u) := by
    have : Continuous fun ε : ℝ => u - ε • (p - q) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have c2 : ∀ᶠ w in 𝓝 u, 0 < ⟪u, w⟫ := by
    have : Continuous fun w => ⟪u, w⟫ := by fun_prop
    exact this.continuousAt.eventually_const_lt (real_inner_self_pos.2 hu)
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((c1.eventually (h.and c2)).and self_mem_nhdsWithin).exists
  have h3 : 0 < ε := h3
  have down : ⟪p - q, u - ε • (p - q)⟫ < 0 := by
    rw [inner_sub_right, real_inner_smul_right]
    linarith [mul_pos h3 (real_inner_self_pos.2 pq)]
  have cross : 0 ≤ ⟪y - z, u - ε • (p - q)⟫ := by rw [e, real_inner_smul_left]; exact mul_nonneg ht h2.le
  generalize u - ε • (p - q) = w at *
  rw [inner_sub_left] at down cross
  rcases h1 with h1 | h1
  · have p1 := le_inner_of_segment (u := w) hp (min_le_left _ _) (min_le_right _ _)
    have q1 := inner_le_of_segment (u := w) hq (le_max_left _ _) (le_max_right _ _)
    linarith
  · -- the two points on the screen where the diagonals cross have the same height, so all four corners are level
    have y1 := inner_le_of_segment (u := w) (openSegment_subset_segment _ _ _ hy) (le_max_left _ _) (le_max_right _ _)
    have z1 := le_inner_of_segment (u := w) (openSegment_subset_segment _ _ _ hz) (min_le_left _ _) (min_le_right _ _)
    obtain ⟨a1, a2⟩ := eq_of_openSegment (w := w) hy (le_max_left _ _) (le_max_right _ _) (by linarith)
    obtain ⟨b1, b2⟩ := eq_of_openSegment (w := -w) (M := -min ⟪b, w⟫ ⟪d, w⟫) hz (by rw [inner_neg_right]; exact neg_le_neg (min_le_left _ _))
      (by rw [inner_neg_right]; exact neg_le_neg (min_le_right _ _)) (by rw [inner_neg_right]; linarith)
    rw [inner_neg_right] at b1 b2
    have p1 := le_inner_of_segment (u := w) hp a1.ge a2.ge
    have q1 := inner_le_of_segment (u := w) hq (neg_injective b1).le (neg_injective b2).le
    linarith

theorem _root_.MinimalityExtra.RisesInView.pos {d : ℝ³} (h : RisesInView x u d) (hL : ¬ IsLocallyRupert (univ.image x)) (hd : d ≠ 0) : 0 < ⟪d, u⟫ := by
  obtain ⟨r, hr, ho, ⟨y, hy, z, hz, t, ht, e⟩, p, hp, q, hq, s, hs, k⟩ := h
  have := front_higher ho.1 (eventually_apart hr ho hL) hy hz ht e hp hq (by rw [k]; exact smul_ne_zero hs.ne' hd)
  rw [k, real_inner_smul_left] at this
  exact pos_of_mul_pos_right this hs.le

theorem _root_.MinimalityExtra.RisesInView.ne_zero {d : ℝ³} (h : RisesInView x u d) : u ≠ 0 := by
  obtain ⟨r, -, ho, -⟩ := h
  exact ho.1

/-! ### Views that no metric allows -/

/-- The trace is the sum of the values at three perpendicular unit vectors. -/
theorem trace_nonpos {k : ℕ} {u w : Fin k → ℝ³} (h : ∀ y : ℝ³, ∑ i, ⟪w i, y⟫ * ⟪u i, y⟫ ≤ 0) : ∑ i, ⟪w i, u i⟫ ≤ 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  calc ∑ i, ⟪w i, u i⟫ = ∑ i, ∑ j, ⟪w i, b j⟫ * ⟪u i, b j⟫ :=
        sum_congr rfl fun i _ => by rw [← b.sum_inner_mul_inner (w i) (u i)]; exact sum_congr rfl fun j _ => by rw [real_inner_comm (b j) (u i)]
    _ = ∑ j, ∑ i, ⟪w i, b j⟫ * ⟪u i, b j⟫ := sum_comm
    _ ≤ 0 := sum_nonpos fun j _ => h (b j)

theorem _root_.MinimalityExtra.viewsWithoutMetricAreLocallyRupert : ViewsWithoutMetricAreLocallyRupert := by
  rintro n k x u w h ⟨i, hi⟩ hy
  by_contra hL
  refine (trace_nonpos hy).not_gt (sum_pos' (fun j _ => ?_) ⟨i, mem_univ _, (h i).pos hL hi⟩)
  by_cases hj : w j = 0
  · rw [hj, inner_zero_left]
  · exact ((h j).pos hL hj).le

theorem _root_.MinimalityExtra.reciprocalViewsAreLocallyRupert : ReciprocalViewsAreLocallyRupert := by
  intro n x u v hu hv
  refine viewsWithoutMetricAreLocallyRupert n 2 x ![u, v] ![v, -u] (fun i => ?_) ⟨0, hv.ne_zero⟩ fun y => ?_
  · fin_cases i
    exacts [hu, hv]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_neg_left]
    exact le_of_eq (by ring)

/-! ### The outline of a capped octahedron -/

/-- A side of the outline is the common edge `A B` of a visible face with the normal `F` and a hidden face with the normal `G`. -/
theorem side {F G A B : ℝ³} {c d : ℝ} (Fu : 0 < ⟪F, u⟫) (Gu : ⟪G, u⟫ < 0) (FA : ⟪F, A⟫ = c) (FB : ⟪F, B⟫ = c) (GA : ⟪G, A⟫ = d) (GB : ⟪G, B⟫ = d) :
    ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ ⟪m, B - A⟫ = 0 ∧ ∀ y, ⟪F, y⟫ ≤ c → ⟪G, y⟫ ≤ d → (⟪F, y⟫ < c ∨ ⟪G, y⟫ < d) → ⟪m, y - A⟫ < 0 := by
  refine ⟨(-⟪G, u⟫) • F + ⟪F, u⟫ • G, ?_, ?_, fun y h1 h2 h => ?_⟩
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_right, FA, FB, GA, GB]; ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_right, FA, GA]
    have Gu := neg_pos.2 Gu
    rcases h with h | h
    · linarith [mul_neg_of_pos_of_neg Gu (sub_neg.2 h), mul_nonpos_of_nonneg_of_nonpos Fu.le (sub_nonpos.2 h2)]
    · linarith [mul_nonpos_of_nonneg_of_nonpos Gu.le (sub_nonpos.2 h1), mul_neg_of_pos_of_neg Fu (sub_neg.2 h)]

/-- The vertices: `e 0`, `e 1`, `e 2`, `q 0`, `q 1`, `q 2`, and the tip `0`. -/
def solid (e q : Fin 3 → ℝ³) : Fin 7 → ℝ³ := ![e 0, e 1, e 2, q 0, q 1, q 2, 0]

/-- The number of `e i`. -/
def E (i : Fin 3) : Fin 7 := ![0, 1, 2] i

/-- The number of `q i`. -/
def Q (i : Fin 3) : Fin 7 := ![3, 4, 5] i

variable {e q f g : Fin 3 → ℝ³} {h C : ℝ³}

theorem solid_E (i : Fin 3) : solid e q (E i) = e i := by fin_cases i <;> rfl

theorem solid_Q (i : Fin 3) : solid e q (Q i) = q i := by fin_cases i <;> rfl

theorem solid_tip : solid e q 6 = 0 := rfl

theorem all7 {P : Fin 7 → Prop} (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h0 : P (E i)) (h1 : P (E j)) (h2 : P (E k)) (h3 : P (Q i)) (h4 : P (Q j))
    (h5 : P (Q k)) (h6 : P 6) : ∀ l, P l := by
  have t := (by decide : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l : Fin 7, l = E i ∨ l = E j ∨ l = E k ∨ l = Q i ∨ l = Q j ∨ l = Q k ∨ l = 6) i j k hij hik hjk
  intro l
  rcases t l with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **The outline of the pairs `i` and `j`** is `e i`, `q j`, `q i`, `e j`. The normal `C` belongs to the face `0`, `e i`, `e j` at the tip. -/
theorem equator {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hf : ∀ i, ⟪f i, q i⟫ = 1 ∧ ⟪f i, e i⟫ < 1 ∧ ∀ j ≠ i, ⟪f i, e j⟫ = 1 ∧ ⟪f i, q j⟫ < 1)
    (hg : ∀ i, ⟪g i, e i⟫ = 1 ∧ ⟪g i, q i⟫ < 1 ∧ ∀ j ≠ i, ⟪g i, q j⟫ = 1 ∧ ⟪g i, e j⟫ < 1)
    (hh : ∀ i, ⟪h, q i⟫ = 1 ∧ ⟪h, e i⟫ < 1) (Ci : ⟪C, e i⟫ = 0) (Cj : ⟪C, e j⟫ = 0) (Ck : 0 < ⟪C, e k⟫) (Cq : ∀ l, 0 < ⟪C, q l⟫)
    (fi : ⟪f i, u⟫ < 0) (fj : ⟪f j, u⟫ < 0) (fk : 0 < ⟪f k, u⟫) (gi : 0 < ⟪g i, u⟫) (gj : 0 < ⟪g j, u⟫) (gk : ⟪g k, u⟫ < 0) (hu : 0 < ⟪h, u⟫) (Cu : 0 < ⟪C, u⟫) :
    HasOutline (solid e q) u ![E i, Q j, Q i, E j] := by
  have hji := hij.symm
  have hki := hik.symm
  have hkj := hjk.symm
  have N : ∀ y, ⟪-C, y⟫ = -⟪C, y⟫ := fun y => inner_neg_left _ _
  refine ⟨by rintro rfl; simp at hu, fin4 ?_ ?_ ?_ ?_⟩
  · -- the side `e i`, `q j`
    obtain ⟨m, m1, m2, m3⟩ := side (A := e i) (B := q j) gi fj (hg i).1 ((hg i).2.2 j hji).1 ((hf j).2.2 i hij).1 (hf j).1
    refine ⟨m, m1, ?_, ?_⟩
    · show ⟪m, solid e q (Q j) - solid e q (E i)⟫ = 0
      rw [solid_E, solid_Q]; exact m2
    show ∀ l, l ≠ E i → l ≠ Q j → ⟪m, solid e q l - solid e q (E i)⟫ < 0
    rw [solid_E]
    refine all7 i j k hij hik hjk (fun h => absurd rfl h) ?_ ?_ ?_ (fun _ h => absurd rfl h) ?_ ?_ <;> intro _ _ <;> simp only [solid_E, solid_Q, solid_tip]
    · exact m3 _ ((hg i).2.2 j hji).2.le (hf j).2.1.le (.inl ((hg i).2.2 j hji).2)
    · exact m3 _ ((hg i).2.2 k hki).2.le ((hf j).2.2 k hkj).1.le (.inl ((hg i).2.2 k hki).2)
    · exact m3 _ (hg i).2.1.le ((hf j).2.2 i hij).2.le (.inl (hg i).2.1)
    · exact m3 _ ((hg i).2.2 k hki).1.le ((hf j).2.2 k hkj).2.le (.inr ((hf j).2.2 k hkj).2)
    · exact m3 _ (by simp) (by simp) (.inl (by simp))
  · -- the side `q j`, `q i`
    obtain ⟨m, m1, m2, m3⟩ := side (A := q j) (B := q i) hu gk (hh j).1 (hh i).1 ((hg k).2.2 j hjk).1 ((hg k).2.2 i hik).1
    refine ⟨m, m1, ?_, ?_⟩
    · show ⟪m, solid e q (Q i) - solid e q (Q j)⟫ = 0
      rw [solid_Q, solid_Q]; exact m2
    show ∀ l, l ≠ Q j → l ≠ Q i → ⟪m, solid e q l - solid e q (Q j)⟫ < 0
    rw [solid_Q]
    refine all7 i j k hij hik hjk ?_ ?_ ?_ (fun _ h => absurd rfl h) (fun h => absurd rfl h) ?_ ?_ <;> intro _ _ <;> simp only [solid_E, solid_Q, solid_tip]
    · exact m3 _ (hh i).2.le ((hg k).2.2 i hik).2.le (.inl (hh i).2)
    · exact m3 _ (hh j).2.le ((hg k).2.2 j hjk).2.le (.inl (hh j).2)
    · exact m3 _ (hh k).2.le (hg k).1.le (.inl (hh k).2)
    · exact m3 _ (hh k).1.le (hg k).2.1.le (.inr (hg k).2.1)
    · exact m3 _ (by simp) (by simp) (.inl (by simp))
  · -- the side `q i`, `e j`
    obtain ⟨m, m1, m2, m3⟩ := side (A := q i) (B := e j) gj fi ((hg j).2.2 i hij).1 (hg j).1 (hf i).1 ((hf i).2.2 j hji).1
    refine ⟨m, m1, ?_, ?_⟩
    · show ⟪m, solid e q (E j) - solid e q (Q i)⟫ = 0
      rw [solid_E, solid_Q]; exact m2
    show ∀ l, l ≠ Q i → l ≠ E j → ⟪m, solid e q l - solid e q (Q i)⟫ < 0
    rw [solid_Q]
    refine all7 i j k hij hik hjk ?_ (fun _ h => absurd rfl h) ?_ (fun h => absurd rfl h) ?_ ?_ ?_ <;> intro _ _ <;> simp only [solid_E, solid_Q, solid_tip]
    · exact m3 _ ((hg j).2.2 i hij).2.le (hf i).2.1.le (.inl ((hg j).2.2 i hij).2)
    · exact m3 _ ((hg j).2.2 k hkj).2.le ((hf i).2.2 k hki).1.le (.inl ((hg j).2.2 k hkj).2)
    · exact m3 _ (hg j).2.1.le ((hf i).2.2 j hji).2.le (.inl (hg j).2.1)
    · exact m3 _ ((hg j).2.2 k hkj).1.le ((hf i).2.2 k hki).2.le (.inr ((hf i).2.2 k hki).2)
    · exact m3 _ (by simp) (by simp) (.inl (by simp))
  · -- the side `e j`, `e i`
    obtain ⟨m, m1, m2, m3⟩ := side (G := -C) (A := e j) (B := e i) (d := 0) fk (by rw [N]; linarith) ((hf k).2.2 j hjk).1 ((hf k).2.2 i hik).1 (by rw [N, Cj, neg_zero])
      (by rw [N, Ci, neg_zero])
    refine ⟨m, m1, ?_, ?_⟩
    · show ⟪m, solid e q (E i) - solid e q (E j)⟫ = 0
      rw [solid_E, solid_E]; exact m2
    show ∀ l, l ≠ E j → l ≠ E i → ⟪m, solid e q l - solid e q (E j)⟫ < 0
    rw [solid_E]
    have Q' : ∀ l, ⟪-C, q l⟫ < 0 := fun l => by rw [N]; linarith [Cq l]
    refine all7 i j k hij hik hjk (fun _ h => absurd rfl h) (fun h => absurd rfl h) ?_ ?_ ?_ ?_ ?_ <;> intro _ _ <;> simp only [solid_E, solid_Q, solid_tip]
    · exact m3 _ (hf k).2.1.le (by rw [N]; linarith) (.inl (hf k).2.1)
    · exact m3 _ ((hf k).2.2 i hik).2.le (Q' i).le (.inr (Q' i))
    · exact m3 _ ((hf k).2.2 j hjk).2.le (Q' j).le (.inr (Q' j))
    · exact m3 _ (hf k).1.le (Q' k).le (.inr (Q' k))
    · exact m3 _ (by simp) (by simp) (.inl (by simp))

/-! ### The diagonals of this outline -/

/-- The diagonals of a quadrilateral with the corners `a b c d` cross on the screen. -/
theorem cross4 {a b c d : ℝ³} {s : ℝ} (h1 : 0 < s * det3 (b - a) (c - a) u) (h2 : 0 < s * det3 (c - a) (d - a) u)
    (h3 : 0 < s * det3 (b - a) (d - a) u) (h4 : 0 < s * det3 (c - b) (d - b) u) :
    ∃ y ∈ openSegment ℝ a c, ∃ z ∈ openSegment ℝ b d, ∃ t : ℝ, y - z = t • u := by
  have L := PentagonOutline.lift a b c d u
  rw [PentagonOutline.area4 a b c d] at h4
  set P := det3 (b - a) (c - a) u
  set R := det3 (c - a) (d - a) u
  set T := det3 (b - a) (d - a) u
  set D := PentagonOutline.vol a b c d
  have L' : (s * P) • (d - a) + (s * R) • (b - a) - (s * T) • (c - a) = (s * D) • u := by
    rw [mul_smul, mul_smul, mul_smul, mul_smul, ← L, ← smul_add, ← smul_sub]
  have h4 : 0 < s * P + s * R - s * T := by linarith
  generalize s * P = P' at *
  generalize s * R = R' at *
  generalize s * T = T' at *
  generalize s * D = D' at *
  have N : 0 < P' + R' := by linarith
  have M : P' + R' ≠ 0 := N.ne'
  refine ⟨((P' + R' - T') / (P' + R')) • a + (T' / (P' + R')) • c, ⟨_, _, div_pos h4 N, div_pos h3 N, ?_, rfl⟩,
    (R' / (P' + R')) • b + (P' / (P' + R')) • d, ⟨_, _, div_pos h2 N, div_pos h1 N, ?_, rfl⟩, -D' / (P' + R'), ?_⟩
  · rw [← add_div, sub_add_cancel, div_self M]
  · rw [← add_div, add_comm, div_self M]
  · ext i
    have L := congrArg (fun z : ℝ³ => z i) L'
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at L ⊢
    field_simp
    linear_combination -L

/-- The difference of two points of the lines `a c` and `b d`. -/
theorem det_of_cross {a b c d y z : ℝ³} {t : ℝ} (hy : y ∈ openSegment ℝ a c) (hz : z ∈ openSegment ℝ b d) (e : y - z = t • u) :
    det3 (c - a) (d - b) (a - b) = t * det3 (c - a) (d - b) u := by
  obtain ⟨p, p', -, -, p1, rfl⟩ := hy
  obtain ⟨r, r', -, -, r1, rfl⟩ := hz
  obtain rfl : p = 1 - p' := by linarith
  obtain rfl : r = 1 - r' := by linarith
  have k : ∀ v, det3 (c - a) (d - b) v = det3 (c - a) (d - b) (v + p' • (c - a) - r' • (d - b)) := fun v => by
    simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have k' : det3 (c - a) (d - b) (t • u) = t * det3 (c - a) (d - b) u := by
    simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
  rw [k (a - b), ← k', ← e]
  congr 1; module

theorem diagonals {i j : Fin 3} (hij : i ≠ j) (ho : HasOutline (solid e q) u ![E i, Q j, Q i, E j]) :
    ∃ y ∈ openSegment ℝ (e i) (q i), ∃ z ∈ openSegment ℝ (q j) (e j), ∃ t : ℝ, y - z = t • u ∧
      ∃ κ : ℝ, 0 < κ ∧ t * κ = det3 (q i - e i) (q j - e j) (e i - e j) * det3 (e i) (e j) u := by
  have hr : Function.Injective ![E i, Q j, Q i, E j] := by clear ho; revert i j; decide
  obtain ⟨s, H⟩ : ∃ s : ℝ, ∀ a l, l ≠ ![E i, Q j, Q i, E j] a → l ≠ ![E i, Q j, Q i, E j] (a + 1) →
      0 < s * S (solid e q) u (![E i, Q j, Q i, E j] a) (![E i, Q j, Q i, E j] (a + 1)) l := by
    rcases ccw_or (by decide) hr ho with k | k
    · exact ⟨1, fun a l h1 h2 => by rw [one_mul]; exact k a l h1 h2⟩
    · refine ⟨-1, fun a l h1 h2 => ?_⟩
      have := k a l h1 h2
      rw [S_neg] at this
      linarith
  have ne := (by decide : ∀ i j : Fin 3, i ≠ j → E i ≠ Q j ∧ E i ≠ Q i ∧ E i ≠ E j ∧ Q j ≠ Q i ∧ Q j ≠ E j ∧ Q i ≠ E j ∧ (6 : Fin 7) ≠ E i ∧ (6 : Fin 7) ≠ E j) i j hij
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := ne
  have h1 : 0 < s * det3 (solid e q (Q j) - solid e q (E i)) (solid e q (Q i) - solid e q (E i)) u := H 0 (Q i) n2.symm n4.symm
  have h3 : 0 < s * det3 (solid e q (Q j) - solid e q (E i)) (solid e q (E j) - solid e q (E i)) u := H 0 (E j) n3.symm n5.symm
  have h4 : 0 < s * det3 (solid e q (Q i) - solid e q (Q j)) (solid e q (E j) - solid e q (Q j)) u := H 1 (E j) n5.symm n6.symm
  have h2 : 0 < s * det3 (solid e q (E j) - solid e q (Q i)) (solid e q (E i) - solid e q (Q i)) u := H 2 (E i) n2 n3
  have h0 : 0 < s * det3 (solid e q (E i) - solid e q (E j)) (solid e q 6 - solid e q (E j)) u := H 3 6 n8 n7
  simp only [solid_E, solid_Q, solid_tip] at h0 h1 h2 h3 h4
  have h2 : 0 < s * det3 (q i - e i) (e j - e i) u := by
    refine h2.trans_eq ?_
    simp only [det3, PiLp.sub_apply]; ring
  obtain ⟨y, hy, z, hz, t, k⟩ := cross4 h1 h2 h3 h4
  have d := det_of_cross hy hz k
  have a1 : s * det3 (e i) (e j) u < 0 := by
    have : det3 (e i - e j) (0 - e j) u = -det3 (e i) (e j) u := by simp only [det3, PiLp.sub_apply, PiLp.zero_apply]; ring
    rw [this] at h0; linarith
  have a2 : s * det3 (q i - e i) (e j - q j) u = s * det3 (q j - e i) (q i - e i) u + s * det3 (q i - e i) (e j - e i) u := by
    simp only [det3, PiLp.sub_apply]; ring
  have a3 : det3 (q i - e i) (q j - e j) (e i - e j) = -det3 (q i - e i) (e j - q j) (e i - q j) := by
    simp only [det3, PiLp.sub_apply]; ring
  have a4 : 0 < s * det3 (q i - e i) (e j - q j) u := by linarith
  have s0 : 0 < s ^ 2 := by
    have : s ≠ 0 := by rintro rfl; simp at a1
    positivity
  have a5 := mul_pos_of_neg_of_neg (neg_neg_of_pos a4) a1
  have a6 : 0 < -(det3 (q i - e i) (e j - q j) u * det3 (e i) (e j) u) := by
    refine pos_of_mul_pos_right (a := s ^ 2) (a5.trans_eq ?_) s0.le
    ring
  exact ⟨y, hy, z, hz, t, k, _, a6, by rw [a3, d]; ring⟩

end ReciprocalViews

open ReciprocalViews in
theorem middlePairIsLocallyRupert : MiddlePairIsLocallyRupert := by
  intro e q f g h a s r he hq ha hf hg hh s0 s1 r0 r1 u v fu0 fu1 gu2 cu fv2 fv1 gv0 cv o
  show IsLocallyRupert (univ.image (solid e q))
  have he' : LinearIndependent ℝ ![e 0, e 1, e 2] := by convert he using 1; ext i; fin_cases i <;> rfl
  have D := ContactMirror.det3_ne_zero he'
  obtain ⟨c0, c1, c2, ⟨c00, c01, c02⟩, -, ⟨c20, c21, c22⟩, -⟩ := CoveringPair.exists_dual D
  have q' : ∀ i, q i = a i 0 • e 0 + a i 1 • e 1 + a i 2 • e 2 := fun i => by rw [hq, Fin.sum_univ_three]
  have c0q : ∀ i, ⟪c0, q i⟫ = a i 0 := fun i => by
    rw [q', inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, c00, c01, c02]; ring
  have c2q : ∀ i, ⟪c2, q i⟫ = a i 2 := fun i => by
    rw [q', inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, c20, c21, c22]; ring
  -- the products with the two views
  have iu : ∀ m, ⟪m, u⟫ = ⟪m, q 2⟫ - ((1 - s) * ⟪m, e 1⟫ + s * ⟪m, q 1⟫) := fun m => by
    simp only [u, inner_sub_right, inner_add_right, real_inner_smul_right]
  have iv : ∀ m, ⟪m, v⟫ = ⟪m, q 0⟫ - ((1 - r) * ⟪m, e 1⟫ + r * ⟪m, q 1⟫) := fun m => by
    simp only [v, inner_sub_right, inner_add_right, real_inner_smul_right]
  have s1' := sub_pos.2 s1
  have r1' := sub_pos.2 r1
  have ou : HasOutline (solid e q) u ![E 0, Q 1, Q 0, E 1] := by
    refine equator (k := 2) (by decide) (by decide) (by decide) hf hg hh c20 c21 (by rw [c22]; exact one_pos) (fun l => by rw [c2q]; exact ha _ _) fu0 fu1 ?_ ?_ ?_ gu2 ?_ ?_
    · rw [iu, (hf 2).1, ((hf 2).2.2 1 (by decide)).1]
      linarith [mul_pos s0 (sub_pos.2 ((hf 2).2.2 1 (by decide)).2)]
    · rw [iu, ((hg 0).2.2 2 (by decide)).1, ((hg 0).2.2 1 (by decide)).1]
      linarith [mul_pos s1' (sub_pos.2 ((hg 0).2.2 1 (by decide)).2)]
    · rw [iu, ((hg 1).2.2 2 (by decide)).1, (hg 1).1]
      linarith [mul_pos s0 (sub_pos.2 (hg 1).2.1)]
    · rw [iu, (hh 2).1, (hh 1).1]
      linarith [mul_pos s1' (sub_pos.2 (hh 1).2)]
    · rw [iu, c2q, c2q, c21]; linarith
  have ov : HasOutline (solid e q) v ![E 2, Q 1, Q 2, E 1] := by
    refine equator (k := 0) (by decide) (by decide) (by decide) hf hg hh c02 c01 (by rw [c00]; exact one_pos) (fun l => by rw [c0q]; exact ha _ _) fv2 fv1 ?_ ?_ ?_ gv0 ?_ ?_
    · rw [iv, (hf 0).1, ((hf 0).2.2 1 (by decide)).1]
      linarith [mul_pos r0 (sub_pos.2 ((hf 0).2.2 1 (by decide)).2)]
    · rw [iv, ((hg 2).2.2 0 (by decide)).1, ((hg 2).2.2 1 (by decide)).1]
      linarith [mul_pos r1' (sub_pos.2 ((hg 2).2.2 1 (by decide)).2)]
    · rw [iv, ((hg 1).2.2 0 (by decide)).1, (hg 1).1]
      linarith [mul_pos r0 (sub_pos.2 (hg 1).2.1)]
    · rw [iv, (hh 0).1, (hh 1).1]
      linarith [mul_pos r1' (sub_pos.2 (hh 1).2)]
    · rw [iv, c0q, c0q, c01]; linarith
  -- the diagonals
  obtain ⟨y, hy, z, hz, t, k, κ, κ0, o1⟩ := diagonals (by decide) ou
  obtain ⟨y', hy', z', hz', t', k', κ', κ0', o2⟩ := diagonals (by decide) ov
  have p1 : (1 - s) • e 1 + s • q 1 ∈ segment ℝ (q 1) (e 1) := ⟨s, 1 - s, s0.le, s1'.le, by ring, add_comm _ _⟩
  have p2 : (1 - r) • e 1 + r • q 1 ∈ segment ℝ (q 1) (e 1) := ⟨r, 1 - r, r0.le, r1'.le, by ring, add_comm _ _⟩
  have d1 : det3 (e 0) (e 1) u = (a 2 2 - s * a 1 2) * det3 (e 0) (e 1) (e 2) := by
    simp only [u, q', det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have d2 : det3 (e 2) (e 1) v = -((a 0 0 - r * a 1 0) * det3 (e 0) (e 1) (e 2)) := by
    simp only [v, q', det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have d3 : det3 (q 2 - e 2) (q 1 - e 1) (e 2 - e 1) = det3 (q 1 - e 1) (q 2 - e 2) (e 1 - e 2) := by
    simp only [det3, PiLp.sub_apply]; ring
  rw [d1] at o1
  rw [d2, d3] at o2
  by_contra hL
  have hu := ou.1
  have hv := ov.1
  have A := eventually_apart (by decide) ou hL
  have B := eventually_apart (by decide) ov hL
  change ∀ᶠ w in 𝓝 u, Apart (e 0) (q 1) (q 0) (e 1) w at A
  change ∀ᶠ w in 𝓝 v, Apart (e 2) (q 1) (q 2) (e 1) w at B
  have m0 := right_mem_segment ℝ (e 0) (q 0)
  have m2 := right_mem_segment ℝ (e 2) (q 2)
  -- the four possible comparisons
  have u1 : 0 ≤ t → 0 < ⟪v, u⟫ := fun h => front_higher hu A hy hz h k m0 p2 hv
  have v1 : 0 ≤ t' → 0 < ⟪u, v⟫ := fun h => front_higher hv B hy' hz' h k' m2 p1 hu
  have u2 : t ≤ 0 → ⟪v, u⟫ < 0 := fun h => by
    have := front_higher hu (A.mono fun _ => Apart.swap) hz hy (neg_nonneg.2 h) (by rw [← neg_sub, k, neg_smul]) p2 m0 (by rw [← neg_sub]; exact neg_ne_zero.2 hv)
    rw [← neg_sub, inner_neg_left] at this
    exact neg_pos.1 this
  have v2 : t' ≤ 0 → ⟪u, v⟫ < 0 := fun h => by
    have := front_higher hv (B.mono fun _ => Apart.swap) hz' hy' (neg_nonneg.2 h) (by rw [← neg_sub, k', neg_smul]) p1 m2 (by rw [← neg_sub]; exact neg_ne_zero.2 hu)
    rw [← neg_sub, inner_neg_left] at this
    exact neg_pos.1 this
  rw [real_inner_comm] at v1 v2
  have o3 : t * t' ≤ 0 := by
    have p := mul_nonneg (mul_nonneg o (mul_nonneg (sub_nonneg.2 cu.le) (sub_nonneg.2 cv.le))) (mul_self_nonneg (det3 (e 0) (e 1) (e 2)))
    refine nonpos_of_mul_nonpos_left (b := κ * κ') ?_ (mul_pos κ0 κ0')
    have : t * t' * (κ * κ') = t * κ * (t' * κ') := by ring
    rw [this, o1, o2]
    linarith
  rcases lt_trichotomy t 0 with h | h | h
  · exact (u2 h.le).not_gt (v1 (nonneg_of_mul_nonpos_right o3 h))
  · exact (u2 h.le).not_gt (u1 h.ge)
  · exact (u1 h.le).not_gt (v2 (nonpos_of_mul_nonpos_right o3 h))

/-! ### An example -/

open ReciprocalViews in
/-- **An example.** The three vertices far from the tip have the coordinates `(2, 5, 4)`, `(4, 2, 5)` and `(5, 4, 2)` for a basis `e` with any lengths and angles. This solid is locally Rupert. Here `P` and
`R` are the same point of the middle pair, at one third of the way from `e 1` to `q 1`. The views are `(11, 8, 1)` and `(2, 11, 7)`, divided by `3`. -/
theorem cyclic_isLocallyRupert (e : Fin 3 → ℝ³) (he : LinearIndependent ℝ e) :
    IsLocallyRupert (univ.image ![e 0, e 1, e 2, (2 : ℝ) • e 0 + (5 : ℝ) • e 1 + (4 : ℝ) • e 2, (4 : ℝ) • e 0 + (2 : ℝ) • e 1 + (5 : ℝ) • e 2,
      (5 : ℝ) • e 0 + (4 : ℝ) • e 1 + (2 : ℝ) • e 2, 0]) := by
  have he' : LinearIndependent ℝ ![e 0, e 1, e 2] := by convert he using 1; ext i; fin_cases i <;> rfl
  obtain ⟨a, b, c, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, -⟩ := CoveringPair.exists_dual (ContactMirror.det3_ne_zero he')
  have three : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i, P i := fun h0 h1 h2 i => by fin_cases i; exacts [h0, h1, h2]
  let q : Fin 3 → ℝ³ := ![(2 : ℝ) • e 0 + (5 : ℝ) • e 1 + (4 : ℝ) • e 2, (4 : ℝ) • e 0 + (2 : ℝ) • e 1 + (5 : ℝ) • e 2, (5 : ℝ) • e 0 + (4 : ℝ) • e 1 + (2 : ℝ) • e 2]
  let N : ℝ → ℝ → ℝ → ℝ³ := fun x y z => x • a + y • b + z • c
  have Ne : ∀ x y z, ⟪N x y z, e 0⟫ = x ∧ ⟪N x y z, e 1⟫ = y ∧ ⟪N x y z, e 2⟫ = z := fun x y z => by
    simp only [N, inner_add_left, real_inner_smul_left, a0, a1, a2, b0, b1, b2, c0, c1, c2]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have N0 := fun x y z => (Ne x y z).1
  have N1 := fun x y z => (Ne x y z).2.1
  have N2 := fun x y z => (Ne x y z).2.2
  have q0 : q 0 = (2 : ℝ) • e 0 + (5 : ℝ) • e 1 + (4 : ℝ) • e 2 := rfl
  have q1 : q 1 = (4 : ℝ) • e 0 + (2 : ℝ) • e 1 + (5 : ℝ) • e 2 := rfl
  have q2 : q 2 = (5 : ℝ) • e 0 + (4 : ℝ) • e 1 + (2 : ℝ) • e 2 := rfl
  refine middlePairIsLocallyRupert e q ![N (-4) 1 1, N 1 (-4) 1, N 1 1 (-4)] ![N 1 (-7 / 8) (-1 / 4), N (-1 / 4) 1 (-7 / 8), N (-7 / 8) (-1 / 4) 1]
    (N (1 / 11) (1 / 11) (1 / 11)) ![![2, 5, 4], ![4, 2, 5], ![5, 4, 2]] (1 / 3) (1 / 3) he ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine three ?_ ?_ ?_ <;> rw [Fin.sum_univ_three] <;> rfl
  · refine three (three ?_ ?_ ?_) (three ?_ ?_ ?_) (three ?_ ?_ ?_) <;> simp
  · refine three ⟨?_, ?_, three ?_ ?_ ?_⟩ ⟨?_, ?_, three ?_ ?_ ?_⟩ ⟨?_, ?_, three ?_ ?_ ?_⟩ <;>
      simp [q0, q1, q2, inner_add_right, real_inner_smul_right, N0, N1, N2] <;> norm_num
  · refine three ⟨?_, ?_, three ?_ ?_ ?_⟩ ⟨?_, ?_, three ?_ ?_ ?_⟩ ⟨?_, ?_, three ?_ ?_ ?_⟩ <;>
      simp [q0, q1, q2, inner_add_right, real_inner_smul_right, N0, N1, N2] <;> norm_num
  · refine three ?_ ?_ ?_ <;> simp only [q0, q1, q2, inner_add_right, real_inner_smul_right, N0, N1, N2] <;> norm_num
  all_goals
    simp [q0, q1, q2, inner_sub_right, inner_add_right, real_inner_smul_right, N0, N1, N2]
    try norm_num
  -- the two tetrahedra
  have D1 : det3 (q 0 - e 0) (q 1 - e 1) (e 0 - e 1) = 10 * det3 (e 0) (e 1) (e 2) := by
    simp only [q0, q1, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have D2 : det3 (q 1 - e 1) (q 2 - e 2) (e 1 - e 2) = 10 * det3 (e 0) (e 1) (e 2) := by
    simp only [q1, q2, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have := mul_self_nonneg (det3 (e 0) (e 1) (e 2))
  simp only [← q0, ← q1, ← q2, D1, D2]
  linarith only [this]

end MinimalityExtra
