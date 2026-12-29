module

public import MinimalityExtra.TricappedSweepHeights
public import MinimalityExtra.LevelOfACorner
public import MinimalityExtra.PairOfOutlines

@[expose] public section

/-!
# A sweep of views through a tetrahedron with three caps: the outlines

The faces that are visible in the views `w - j y + R z`, the rims, and what follows from them.

* `openings`: the four kinds of views between `Rs` and the end of the sweep can be opened.
* `has_two_peaks`: after the wall `Rb` the views with `W` on the rim can be opened.
* `gM`: the inequality from the quadrilateral `0`, `6`, `3`, `5`.
* `limit`: a limit of views with the outline `r` has a nonnegative product with each vector whose turns have the right signs.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront

namespace Minimality.TricappedSweep

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g u : ℝ³} {j R : ℝ}

/-! ### Faces -/

/-- The face `t` is visible. -/
def Front (x : Fin 7 → ℝ³) (t : Finset (Fin 7)) (u : ℝ³) : Prop := ∃ m, IsOuterNormal x t m ∧ 0 < ⟪m, u⟫

/-- The face `t` is hidden. -/
def Back (x : Fin 7 → ℝ³) (t : Finset (Fin 7)) (u : ℝ³) : Prop := ∃ m, IsOuterNormal x t m ∧ ⟪m, u⟫ < 0

theorem edge {t t' : Finset (Fin 7)} (h : Front x t u) (h' : Back x t' u)
    (a c : Fin 7) (k : a ∈ t ∧ c ∈ t ∧ a ∈ t' ∧ c ∈ t' ∧ ∀ i ∈ t, i ∈ t' → i = a ∨ i = c := by decide) : Side x u a c := by
  obtain ⟨m, n, p⟩ := h
  obtain ⟨m', n', p'⟩ := h'
  exact side n n' p p' a c k

theorem front_of {t : Finset (Fin 7)} (hS : ∃ m, IsOuterNormal x t m) {q : ℝ} (k : ∀ m, IsOuterNormal x t m → ∃ K : ℝ, 0 < K ∧ ⟪m, u⟫ = K * q)
    (h : 0 < q) : Front x t u := by
  obtain ⟨m, n⟩ := hS
  obtain ⟨K, K0, e⟩ := k m n
  exact ⟨m, n, e ▸ mul_pos K0 h⟩

theorem back_of {t : Finset (Fin 7)} (hS : ∃ m, IsOuterNormal x t m) {q : ℝ} (k : ∀ m, IsOuterNormal x t m → ∃ K : ℝ, 0 < K ∧ ⟪m, u⟫ = K * q)
    (h : q < 0) : Back x t u := by
  obtain ⟨m, n⟩ := hS
  obtain ⟨K, K0, e⟩ := k m n
  exact ⟨m, n, e ▸ mul_neg_of_pos_of_neg K0 h⟩

/-- The ten faces in a view with the coordinates `⟪e, u⟫ = -y₁`, `⟪f, u⟫ = -y₂`, `⟪g, u⟫ = -y₃`. -/
structure Faces (x : Fin 7 → ℝ³) (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (u : ℝ³) (y1 y2 y3 : ℝ) : Prop where
  f123 : y1 + y2 + y3 < 0 → Front x {1, 2, 3} u
  p035 : 0 < d 1 * y2 + b 1 2 * y1 → Front x {0, 3, 5} u
  n035 : d 1 * y2 + b 1 2 * y1 < 0 → Back x {0, 3, 5} u
  p025 : 0 < d 1 * y3 + b 1 3 * y1 → Front x {0, 2, 5} u
  n025 : d 1 * y3 + b 1 3 * y1 < 0 → Back x {0, 2, 5} u
  n036 : d 2 * y1 + b 2 1 * y2 < 0 → Back x {0, 3, 6} u
  p016 : 0 < d 2 * y3 + b 2 3 * y2 → Front x {0, 1, 6} u
  n016 : d 2 * y3 + b 2 3 * y2 < 0 → Back x {0, 1, 6} u
  p024 : 0 < d 3 * y1 + b 3 1 * y3 → Front x {0, 2, 4} u
  n024 : d 3 * y1 + b 3 1 * y3 < 0 → Back x {0, 2, 4} u
  p014 : 0 < d 3 * y2 + b 3 2 * y3 → Front x {0, 1, 4} u
  n014 : d 3 * y2 + b 3 2 * y3 < 0 → Back x {0, 1, 4} u
  p235 : 0 < y1 - d 1 * (y1 + y2 + y3) → Front x {2, 3, 5} u
  p136 : 0 < y2 - d 2 * (y1 + y2 + y3) → Front x {1, 3, 6} u
  n136 : y2 - d 2 * (y1 + y2 + y3) < 0 → Back x {1, 3, 6} u
  p124 : 0 < y3 - d 3 * (y1 + y2 + y3) → Front x {1, 2, 4} u
  n124 : y3 - d 3 * (y1 + y2 + y3) < 0 → Back x {1, 2, 4} u

theorem faces_at (hS : Solid x) (F : Frame x d b e f g) {y1 y2 y3 : ℝ} (ce : ⟪e, u⟫ = -y1) (cf : ⟪f, u⟫ = -y2) (cg : ⟪g, u⟫ = -y3) :
    Faces x d b u y1 y2 y3 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := F.signs
  simp only [E2] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  have q1 : ∀ m, IsOuterNormal x {1, 2, 3} m → ∃ K : ℝ, 0 < K ∧ ⟪m, u⟫ = K * -(y1 + y2 + y3) := fun m h => by
    obtain ⟨K, K0, k⟩ := s1 m h; exact ⟨K, K0, by rw [k u, ce, cf, cg]; ring⟩
  have q2 : ∀ m, IsOuterNormal x {0, 3, 5} m → ∃ K : ℝ, 0 < K ∧ ⟪m, u⟫ = K * (d 1 * y2 + b 1 2 * y1) := fun m h => by
    obtain ⟨K, K0, k⟩ := s2 m h; exact ⟨K, K0, by rw [k u, ce, cf]; ring⟩
  have q3 : ∀ m, IsOuterNormal x {0, 2, 5} m → ∃ K : ℝ, 0 < K ∧ ⟪m, u⟫ = K * (d 1 * y3 + b 1 3 * y1) := fun m h => by
    obtain ⟨K, K0, k⟩ := s3 m h; exact ⟨K, K0, by rw [k u, ce, cg]; ring⟩
  have q4 : ∀ m, IsOuterNormal x {0, 3, 6} m → ∃ K : ℝ, 0 < K ∧ ⟪m, u⟫ = K * (d 2 * y1 + b 2 1 * y2) := fun m h => by
    obtain ⟨K, K0, k⟩ := s4 m h; exact ⟨K, K0, by rw [k u, ce, cf]; ring⟩
  have q5 : ∀ m, IsOuterNormal x {0, 1, 6} m → ∃ K : ℝ, 0 < K ∧ ⟪m, u⟫ = K * (d 2 * y3 + b 2 3 * y2) := fun m h => by
    obtain ⟨K, K0, k⟩ := s5 m h; exact ⟨K, K0, by rw [k u, cf, cg]; ring⟩
  have q6 : ∀ m, IsOuterNormal x {0, 2, 4} m → ∃ K : ℝ, 0 < K ∧ ⟪m, u⟫ = K * (d 3 * y1 + b 3 1 * y3) := fun m h => by
    obtain ⟨K, K0, k⟩ := s6 m h; exact ⟨K, K0, by rw [k u, ce, cg]; ring⟩
  have q7 : ∀ m, IsOuterNormal x {0, 1, 4} m → ∃ K : ℝ, 0 < K ∧ ⟪m, u⟫ = K * (d 3 * y2 + b 3 2 * y3) := fun m h => by
    obtain ⟨K, K0, k⟩ := s7 m h; exact ⟨K, K0, by rw [k u, cf, cg]; ring⟩
  have q8 : ∀ m, IsOuterNormal x {2, 3, 5} m → ∃ K : ℝ, 0 < K ∧ ⟪m, u⟫ = K * (y1 - d 1 * (y1 + y2 + y3)) := fun m h => by
    obtain ⟨K, K0, k⟩ := s8 m h; exact ⟨K, K0, by rw [k u, ce, cf, cg]; ring⟩
  have q9 : ∀ m, IsOuterNormal x {1, 3, 6} m → ∃ K : ℝ, 0 < K ∧ ⟪m, u⟫ = K * (y2 - d 2 * (y1 + y2 + y3)) := fun m h => by
    obtain ⟨K, K0, k⟩ := s9 m h; exact ⟨K, K0, by rw [k u, ce, cf, cg]; ring⟩
  have q10 : ∀ m, IsOuterNormal x {1, 2, 4} m → ∃ K : ℝ, 0 < K ∧ ⟪m, u⟫ = K * (y3 - d 3 * (y1 + y2 + y3)) := fun m h => by
    obtain ⟨K, K0, k⟩ := s10 m h; exact ⟨K, K0, by rw [k u, ce, cf, cg]; ring⟩
  have h1 := hS {1, 2, 3} (by decide)
  have h2 := hS {0, 3, 5} (by decide)
  have h3 := hS {0, 2, 5} (by decide)
  have h4 := hS {0, 3, 6} (by decide)
  have h5 := hS {0, 1, 6} (by decide)
  have h6 := hS {0, 2, 4} (by decide)
  have h7 := hS {0, 1, 4} (by decide)
  have h8 := hS {2, 3, 5} (by decide)
  have h9 := hS {1, 3, 6} (by decide)
  have h10 := hS {1, 2, 4} (by decide)
  exact ⟨fun k => front_of h1 q1 (neg_pos.2 k), front_of h2 q2, back_of h2 q2, front_of h3 q3, back_of h3 q3, back_of h4 q4, front_of h5 q5,
    back_of h5 q5, front_of h6 q6, back_of h6 q6, front_of h7 q7, back_of h7 q7, front_of h8 q8, front_of h9 q9, back_of h9 q9, front_of h10 q10,
        back_of h10 q10⟩

/-! ### The faces in the views of the sweep -/

/-- The faces that are the same along the sweep. -/
structure Fixed (x : Fin 7 → ℝ³) (u : ℝ³) : Prop where
  f123 : Front x {1, 2, 3} u
  f235 : Front x {2, 3, 5} u
  b036 : Back x {0, 3, 6} u
  b016 : Back x {0, 1, 6} u
  b014 : Back x {0, 1, 4} u
  b136 : Back x {1, 3, 6} u

/-- The signs that change along the sweep. -/
structure Change (x : Fin 7 → ℝ³) (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (j R : ℝ) : Prop where
  b035 : R < Rb d b j → Back x {0, 3, 5} (sv x j R)
  f035 : Rb d b j < R → Front x {0, 3, 5} (sv x j R)
  f025 : R < R1 d b j → Front x {0, 2, 5} (sv x j R)
  b025 : R1 d b j < R → Back x {0, 2, 5} (sv x j R)
  f024 : R < R0 d b j → Front x {0, 2, 4} (sv x j R)
  b024 : R0 d b j < R → Back x {0, 2, 4} (sv x j R)
  f124 : R < Rc d j → Front x {1, 2, 4} (sv x j R)
  b124 : Rc d j < R → Back x {1, 2, 4} (sv x j R)

theorem sweep_faces (hS : Solid x) (F : Frame x d b e f g) (S : Shape d b) (r : Rows x d b) (hj : d 2 < j)
    (s : Rs d b j < R) (u2 : R * d 2 < j * b 2 1) : Fixed x (sv x j R) ∧ Change x d b j R := by
  obtain ⟨ce, cf, cg⟩ := coords F j R
  have H := faces_at (u := sv x j R) (y1 := R) (y2 := -j) (y3 := j - 1 - R) hS F (by rw [ce]) (by rw [cf, neg_neg]) (by rw [cg]; ring)
  have j1 : 1 < j := S.h2.trans_lt hj
  have j0 : 0 < j := zero_lt_one.trans j1
  have R0' : 0 < R := (le_max_left _ _).trans_lt s
  have P := F.T.ci.d0
  have B12 := F.T.ci.b0
  have B23 := F.T.cj.b1
  have B32 := F.T.ck.b1
  have d3 := F.T.ck.d0
  have B21 := F.T.cj.b0
  have s' : j * (1 - d 3 / b 3 2) - 1 < R := (le_max_right _ _).trans_lt s
  have h7 : d 3 * -j + b 3 2 * (j - 1 - R) < 0 := by
    have k := mul_lt_mul_of_pos_right s' B32
    have e : (j * (1 - d 3 / b 3 2) - 1) * b 3 2 = j * (b 3 2 - d 3) - b 3 2 := by field_simp
    rw [e] at k
    linarith
  have h5 : d 2 * (j - 1 - R) + b 2 3 * -j < 0 := by
    have k : d 2 * b 3 2 * (j - 1 - R) < d 3 * d 2 * j := by
      have := mul_lt_mul_of_neg_left h7 (neg_neg_of_pos F.T.cj.d0)
      linarith
    have k' : d 3 * d 2 * j < b 2 3 * b 3 2 * j := by
      have := mul_lt_mul_of_pos_right F.T.jk j0
      linarith
    have : (d 2 * (j - 1 - R) - b 2 3 * j) * b 3 2 < 0 := by linarith
    have := neg_of_mul_neg_left this B32.le
    linarith
  refine ⟨⟨H.f123 (by linarith), H.p235 (by linarith), H.n036 (by linarith), H.n016 h5, H.n014 h7, H.n136 (by linarith)⟩, ?_⟩
  refine ⟨fun h => H.n035 ?_, fun h => H.p035 ?_, fun h => H.p025 ?_, fun h => H.n025 ?_, fun h => H.p024 ?_, fun h => H.n024 ?_,
    fun h => H.p124 (by unfold Rc at h; linarith), fun h => H.n124 (by unfold Rc at h; linarith)⟩
  · rw [Rb, lt_div_iff₀ B12] at h; linarith
  · rw [Rb, div_lt_iff₀ B12] at h; linarith
  · rw [R1, lt_div_iff₀ (sub_pos.2 S.c13)] at h; linarith
  · rw [R1, div_lt_iff₀ (sub_pos.2 S.c13)] at h; linarith
  · rw [R0, lt_div_iff₀ (sub_pos.2 r.b31)] at h; linarith
  · rw [R0, div_lt_iff₀ (sub_pos.2 r.b31)] at h; linarith

/-- Up to a little after `Rb` the face `036` stays hidden. -/
theorem below_Rb (F : Frame x d b e f g) (hj : 0 < j) (h : R ≤ Rb d b j) : R * d 2 < j * b 2 1 := by
  have B12 := F.T.ci.b0
  rw [Rb, le_div_iff₀ B12] at h
  have k1 := mul_le_mul_of_nonneg_right h F.T.cj.d0.le
  have k2 := mul_lt_mul_of_pos_left F.T.ij hj
  refine lt_of_mul_lt_mul_right (a := b 1 2) ?_ B12.le
  linarith

/-! ### The heights of the caps -/

/-- `4` is above the hub, if the three corners of the base are. -/
theorem four_pos (F : Frame x d b e f g) (r : Rows x d b) (N : 0 < ht x j R 3) (T : ht x j R 3 < ht x j R 1) (X : ht x j R 3 < ht x j R 2) : 0 <
    ht x j R 4 := by
  have h4 := cap_height F.T.ck j R
  refine pos_of_mul_pos_right (a := D d b 3 1 2) ?_ F.T.ck.D0.le
  rw [h4]
  have t1 := mul_lt_mul_of_pos_left T F.T.ck.b0
  have t2 := mul_lt_mul_of_pos_left X F.T.ck.b1
  have t3 := mul_pos (sub_pos.2 r.b31) N
  have t4 := mul_pos F.T.ck.b1 N
  linarith

/-! ### The outlines -/

theorem unimodal {k : ℕ} (hk : 2 ≤ k) {l : Fin (k + 1) → Fin 7} (inj : Function.Injective l) (hu : u ≠ 0) (s : ∀ i, Side x u (l i) (l (i + 1))) (p : Fin (k + 1))
    (hp : ∀ i, i ≠ p → i ≠ p + 1 → ⟪x (l i), u⟫ < ⟪x (l (i - 1)), u⟫ ∨ ⟪x (l i), u⟫ < ⟪x (l (i + 1)), u⟫) : IsLocallyRupert (univ.image x) :=
  LeverPentagon.locallyRupert_of_outline hk inj ⟨hu, s⟩ p hp

theorem lower {a c : Fin 7} (h : ht x j R a < ht x j R c) : ⟪x a, sv x j R⟫ < ⟪x c, sv x j R⟫ := inner_lt h

theorem lower_hub {c : Fin 7} (h : 0 < ht x j R c) : ⟪x 0, sv x j R⟫ < ⟪x c, sv x j R⟫ := inner_lt (by simpa [ht] using h)

theorem openings (hS : Solid x) (F : Frame x d b e f g) (S : Shape d b) (r : Rows x d b) (hj : d 2 < j) : Openings x d b j := by
  have j1 : 1 < j := S.h2.trans_lt hj
  have j0 : 0 < j := zero_lt_one.trans j1
  have V : ∀ R, Rs d b j < R → R < Rb d b j → Fixed x (sv x j R) ∧ Change x d b j R :=
    fun R s h => sweep_faces hS F S r hj s (below_Rb F j0 h.le)
  refine ⟨fun R s h1 hb h0 hc G => ?_, fun R s h1 hb h0 hc G W => ?_, fun R s h1 hb h0 hc G X => ?_, fun R s h1 hb h0 hc G => ?_⟩
  all_goals obtain ⟨K, C⟩ := V R s hb
  all_goals have N4 := four_pos F r G.N G.T G.X
  · refine unimodal (u := sv x j R) (k := 4) (l := ![0, 4, 1, 3, 5]) (by norm_num) (by decide) (sv_ne (R := R) F j0.ne') (fun i => ?_) 1 (fun i i1 i2 => ?_)
    · fin_cases i
      exacts [edge (C.f024 h0) K.b014 0 4, edge (C.f124 hc) K.b014 4 1, edge K.f123 K.b136 1 3, edge K.f235 (C.b035 hb) 3 5,
        edge (C.f025 h1) (C.b035 hb) 5 0]
    · fin_cases i
      exacts [Or.inr (lower_hub N4), absurd rfl i1, absurd rfl i2, Or.inl (lower G.T), Or.inl (lower G.E)]
  · -- the view along the face `HmW`, scaled
    have R0' : 0 < R := (le_max_left _ _).trans_lt s
    have B12 := F.T.ci.b0
    have P := F.T.ci.d0
    have eray : ViewsAlongAHubFace.ray x (j / R) (1 - (j - 1) / R) = R⁻¹ • sv x j R := by
      simp only [ViewsAlongAHubFace.ray, sv, yv, zv]
      match_scalars <;> field_simp <;> ring
    have H : ∀ a : Fin 7, ⟪x a - x 0, ViewsAlongAHubFace.ray x (j / R) (1 - (j - 1) / R)⟫ = R⁻¹ * ht x j R a := fun a => by
      rw [eray, real_inner_smul_right, ht]
    have mono : ∀ {p q : ℝ}, p < q → R⁻¹ * p < R⁻¹ * q := fun h => mul_lt_mul_of_pos_left h (inv_pos.2 R0')
    have z1 : 1 - (j - 1) / R ≤ 1 := by
      have := div_nonneg (by linarith : (0 : ℝ) ≤ j - 1) R0'.le
      linarith
    have ed : d 1 * (1 - (j - 1) / R) * R = d 1 * (R - j + 1) := by field_simp; ring
    have hb' := hb
    rw [Rb, lt_div_iff₀ B12] at hb'
    have h1' := h1
    rw [R1, lt_div_iff₀ (sub_pos.2 S.c13)] at h1'
    have h0' := h0
    rw [R0, div_lt_iff₀ (sub_pos.2 r.b31)] at h0'
    have C' : ViewsAlongAHubFace.Cell d b (j / R) (1 - (j - 1) / R) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [mul_div_assoc', lt_div_iff₀ R0']; linarith
      · have e : j / R + (1 - (j - 1) / R) - 1 = 1 / R := by field_simp; ring
        rw [e, mul_one_div, lt_div_iff₀ R0']
        have : (1 - (j - 1) / R) * R = R - j + 1 := by field_simp; ring
        unfold Rc at hc; linarith
      · have e : j / R + (1 - (j - 1) / R) - 1 = 1 / R := by field_simp; ring
        rw [e, mul_one_div]
        exact (div_lt_div_iff_of_pos_right R0').2 hj
      · have : b 3 1 * (1 - (j - 1) / R) = b 3 1 * (R - j + 1) / R := by field_simp; ring
        rw [this, lt_div_iff₀ R0']; linarith
    have h13 : d 1 * (1 - (j - 1) / R) < b 1 3 := by
      refine lt_of_mul_lt_mul_right (a := R) ?_ R0'.le
      linarith
    have far : b 1 3 - d 1 * (1 - (j - 1) / R) ≤ D d b 1 2 3 := by
      have k : d 1 * ((j - 1) / R) ≤ b 1 2 := by
        rw [mul_div_assoc', div_le_iff₀ R0']
        -- `(j - 1) d₁ < b₁₂ R`
        have l0 : (j - 1) * b 3 1 < R * (b 3 1 - d 3) := h0'
        have u1 : d 2 / b 2 1 < 1 := (div_lt_one F.T.cj.b0).2 r.b21
        have su : d 1 * (d 2 / b 2 1) ≤ b 1 2 := by
          rw [mul_div_assoc', div_le_iff₀ F.T.cj.b0]; exact F.T.ij.le
        have fl : b 3 1 - d 3 ≤ b 3 1 * (d 2 / b 2 1) := by
          have k := mul_le_mul_of_nonneg_left r.fold F.T.ck.b0.le
          have e : b 3 1 * (d 3 / b 3 1 + d 2 / b 2 1) = d 3 + b 3 1 * (d 2 / b 2 1) := by
            have := F.T.ck.b0.ne'; field_simp
          rw [e, mul_one] at k; linarith
        have m1 : j - 1 ≤ R * (d 2 / b 2 1) := by
          refine le_of_mul_le_mul_right (a := b 3 1) ?_ F.T.ck.b0
          have := mul_le_mul_of_nonneg_left fl R0'.le
          linarith
        have m2 := mul_le_mul_of_nonneg_left m1 P.le
        have m3 := mul_le_mul_of_nonneg_left su R0'.le
        linarith
      have e : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
      rw [e]; linarith
    refine ViewsAlongAHubFace.level hS F C' h13 z1 far ?_ ?_ ?_ ?_ ?_ <;> simp only [H]
    · exact mono G.T
    · exact mono G.X
    · exact mono W
    · exact mul_pos (inv_pos.2 R0') G.N
    · exact mono G.E
  · refine unimodal (u := sv x j R) (k := 5) (l := ![0, 4, 2, 1, 3, 5]) (by norm_num) (by decide) (sv_ne (R := R) F j0.ne') (fun i => ?_) 1 (fun i i1 i2 => ?_)
    · fin_cases i
      exacts [edge (C.f024 h0) K.b014 0 4, edge (C.f024 h0) (C.b124 hc) 4 2, edge K.f123 (C.b124 hc) 2 1, edge K.f123 K.b136 1 3,
        edge K.f235 (C.b035 hb) 3 5, edge (C.f025 h1) (C.b035 hb) 5 0]
    · fin_cases i
      exacts [Or.inr (lower_hub N4), absurd rfl i1, absurd rfl i2, Or.inl (lower X), Or.inl (lower G.T), Or.inl (lower G.E)]
  · refine unimodal (u := sv x j R) (k := 4) (l := ![0, 2, 1, 3, 5]) (by norm_num) (by decide) (sv_ne (R := R) F j0.ne') (fun i => ?_) 1 (fun i i1 i2 => ?_)
    · fin_cases i
      exacts [edge (C.f025 h1) (C.b024 h0) 0 2, edge K.f123 (C.b124 hc) 2 1, edge K.f123 K.b136 1 3, edge K.f235 (C.b035 hb) 3 5,
        edge (C.f025 h1) (C.b035 hb) 5 0]
    · fin_cases i
      exacts [Or.inr (lower_hub (G.N.trans G.X)), absurd rfl i1, absurd rfl i2, Or.inl (lower G.T), Or.inl (lower G.E)]

/-- After the wall `Rb`, in the two views with `4` on the rim. -/
theorem has_two_peaks (hS : Solid x) (F : Frame x d b e f g) (S : Shape d b) (r : Rows x d b) (hj : d 2 < j) (s : Rs d b j < R)
    (u2 : R * d 2 < j * b 2 1) (hb : Rb d b j < R) (T : ht x j R 3 < ht x j R 1) (m0 : 0 < ht x j R 2) (W0 : 0 < ht x j R 4)
    (h : R < R0 d b j ∧ Rc d j < R ∧ ht x j R 1 < ht x j R 2 ∨ R0 d b j < R ∧ R < Rc d j ∧ R < R1 d b j ∧ ht x j R 1 < ht x j R 4) : IsLocallyRupert
        (univ.image x) := by
  have j0 : 0 < j := (zero_lt_one.trans_le S.h2).trans hj
  obtain ⟨K, C⟩ := sweep_faces hS F S r hj s u2
  rcases h with ⟨h0, hc, h12⟩ | ⟨h0, hc, h1, h14⟩
  · refine unimodal (u := sv x j R) (k := 4) (l := ![0, 4, 2, 1, 3]) (by norm_num) (by decide) (sv_ne (R := R) F j0.ne') (fun i => ?_) 1 (fun i i1 i2 => ?_)
    · fin_cases i
      exacts [edge (C.f024 h0) K.b014 0 4, edge (C.f024 h0) (C.b124 hc) 4 2, edge K.f123 (C.b124 hc) 2 1, edge K.f123 K.b136 1 3,
        edge (C.f035 hb) K.b036 3 0]
    · fin_cases i
      exacts [Or.inr (lower_hub W0), absurd rfl i1, absurd rfl i2, Or.inl (lower h12), Or.inl (lower T)]
  · refine unimodal (u := sv x j R) (k := 4) (l := ![0, 2, 4, 1, 3]) (by norm_num) (by decide) (sv_ne (R := R) F j0.ne') (fun i => ?_) 1 (fun i i1 i2 => ?_)
    · fin_cases i
      exacts [edge (C.f025 h1) (C.b024 h0) 0 2, edge (C.f124 hc) (C.b024 h0) 2 4, edge (C.f124 hc) K.b014 4 1, edge K.f123 K.b136 1 3,
        edge (C.f035 hb) K.b036 3 0]
    · fin_cases i
      exacts [Or.inr (lower_hub m0), absurd rfl i1, absurd rfl i2, Or.inl (lower h14), Or.inl (lower T)]

/-! ### The row of the quadrilateral `0 6 3 5` -/

theorem gM (hS : Solid x) (F : Frame x d b e f g) (S : Shape d b) (hN : ¬ IsLocallyRupert (univ.image x)) :
    0 ≤ ⟪x 6 - x 0, (x 3 - x 0) - d 2 • yv x - d 1 • zv x⟫ := by
  have P := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have B12 := F.T.ci.b0
  have B13 := F.T.ci.b1
  have B21 := F.T.cj.b0
  have B23 := F.T.cj.b1
  have B31 := F.T.ck.b0
  have B32 := F.T.ck.b1
  obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ³, V = fun t => (x 3 - x 0) - (d 2 - t) • yv x - (d 1 - t) • zv x := ⟨_, rfl⟩
  have c : Continuous fun t => ⟪x 6 - x 0, V t⟫ := by rw [hV]; fun_prop
  have v0 : V 0 = (x 3 - x 0) - d 2 • yv x - d 1 • zv x := by rw [hV]; simp
  rw [← v0]
  refine lim0 c ?_
  have ev : ∀ {p : ℝ → ℝ}, Continuous p → 0 < p 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < p t := fun c h => ev0 c h
  have p3 : 0 < d 1 * (d 1 + d 2 - 1) - b 1 3 * d 1 := by
    have := mul_pos P (show 0 < d 1 + d 2 - 1 - b 1 3 by linarith [S.c13, S.h2])
    linarith
  have p5 : 0 < d 2 * (d 1 + d 2 - 1) - b 2 3 * d 2 := by
    have := mul_pos d2 (show 0 < d 1 + d 2 - 1 - b 2 3 by linarith [S.c23, S.h1])
    linarith
  have p6 : 0 < b 3 1 * (d 1 + d 2 - 1) - d 3 * d 1 := by
    have k : d 3 * d 1 < b 1 3 * b 3 1 := by have := F.T.ik; linarith
    have := mul_le_mul_of_nonneg_left (show b 1 3 ≤ d 1 + d 2 - 1 by linarith [S.c13, S.h2]) B31.le
    linarith
  have p7 : 0 < b 3 2 * (d 1 + d 2 - 1) - d 3 * d 2 := by
    have k : d 3 * d 2 < b 2 3 * b 3 2 := by have := F.T.jk; linarith
    have := mul_le_mul_of_nonneg_left (show b 2 3 ≤ d 1 + d 2 - 1 by linarith [S.c23, S.h1]) B32.le
    linarith
  have near : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < d 1 ∧ t < d 2 ∧
      0 < d 1 * (d 1 - t + (d 2 - t) - 1) - b 1 3 * (d 1 - t) ∧ 0 < d 2 * (d 1 - t + (d 2 - t) - 1) - b 2 3 * (d 2 - t) ∧
      0 < b 3 1 * (d 1 - t + (d 2 - t) - 1) - d 3 * (d 1 - t) ∧ 0 < b 3 2 * (d 1 - t + (d 2 - t) - 1) - d 3 * (d 2 - t) ∧
      0 < d 3 + (d 1 - t) + (d 2 - t) - 1 := by
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    refine ((ev (p := fun t => d 1 - t) (by fun_prop) (by simpa using P)).mono fun t h => sub_pos.1 h).and ?_
    refine ((ev (p := fun t => d 2 - t) (by fun_prop) (by simpa using d2)).mono fun t h => sub_pos.1 h).and ?_
    refine (ev (p := fun t => d 1 * (d 1 - t + (d 2 - t) - 1) - b 1 3 * (d 1 - t)) (by fun_prop) (by simpa using p3)).and ?_
    refine (ev (p := fun t => d 2 * (d 1 - t + (d 2 - t) - 1) - b 2 3 * (d 2 - t)) (by fun_prop) (by simpa using p5)).and ?_
    refine (ev (p := fun t => b 3 1 * (d 1 - t + (d 2 - t) - 1) - d 3 * (d 1 - t)) (by fun_prop) (by simpa using p6)).and ?_
    refine (ev (p := fun t => b 3 2 * (d 1 - t + (d 2 - t) - 1) - d 3 * (d 2 - t)) (by fun_prop) (by simpa using p7)).and ?_
    exact ev (p := fun t => d 3 + (d 1 - t) + (d 2 - t) - 1) (by fun_prop) (by simp only [sub_zero]; linarith [S.h1, S.h2])
  refine near.mono fun t ⟨t0, ta, tf, q3, q5, q6, q7, q10⟩ => ?_
  obtain ⟨a, ea⟩ : ∃ a, a = d 1 - t := ⟨_, rfl⟩
  obtain ⟨c', ec⟩ : ∃ c', c' = d 2 - t := ⟨_, rfl⟩
  have a0 : 0 < a := by linarith
  have f0 : 0 < c' := by linarith
  have eV : V t = (x 3 - x 0) - c' • yv x - a • zv x := by rw [hV, ea, ec]
  rw [← ea, ← ec] at q3 q5 q6 q7 q10
  have ce : ⟪e, V t⟫ = a := by
    rw [eV]; simp only [yv, zv, inner_sub_right, real_inner_smul_right, F.e1, F.e2, F.e3]; ring
  have cf : ⟪f, V t⟫ = c' := by
    rw [eV]; simp only [yv, zv, inner_sub_right, real_inner_smul_right, F.f1, F.f2, F.f3]; ring
  have cg : ⟪g, V t⟫ = 1 - a - c' := by
    rw [eV]; simp only [yv, zv, inner_sub_right, real_inner_smul_right, F.g1, F.g2, F.g3]; ring
  have H := faces_at (u := V t) (y1 := -a) (y2 := -c') (y3 := a + c' - 1) hS F (by rw [ce, neg_neg]) (by rw [cf, neg_neg]) (by rw [cg]; ring)
  have s035 : Back x {0, 3, 5} (V t) := H.n035 (by linarith [mul_pos P f0, mul_pos B12 a0])
  have s036 : Back x {0, 3, 6} (V t) := H.n036 (by linarith [mul_pos d2 a0, mul_pos B21 f0])
  have s025 : Front x {0, 2, 5} (V t) := H.p025 (by linarith)
  have s016 : Front x {0, 1, 6} (V t) := H.p016 (by linarith)
  have s235 : Front x {2, 3, 5} (V t) := H.p235 (by
    have : a < d 1 := by linarith
    linarith)
  have s136 : Front x {1, 3, 6} (V t) := H.p136 (by
    have : c' < d 2 := by linarith
    linarith)
  have V0 : V t ≠ 0 := fun h => by
    rw [h, inner_zero_right] at ce; linarith
  have hO : HasOutline x (V t) ![0, 6, 3, 5] := by
    refine ⟨V0, fun i => ?_⟩
    fin_cases i
    exacts [edge s016 s036 0 6, edge s136 s036 6 3, edge s235 s035 3 5, edge s025 s035 5 0]
  -- the direction of the view in terms of `6`, `5` and `3`
  have det0 : 0 < b 2 1 * b 1 2 - b 2 1 * 0 - d 2 * d 1 := by have := F.T.ij; linarith
  obtain ⟨Δ, eΔ⟩ : ∃ Δ, Δ = b 1 2 * b 2 1 - d 1 * d 2 := ⟨_, rfl⟩
  have Δ0 : 0 < Δ := by have := F.T.ij; linarith
  obtain ⟨p, ep⟩ : ∃ p, p = (a * b 1 2 + c' * d 1) / Δ := ⟨_, rfl⟩
  obtain ⟨q, eq⟩ : ∃ q, q = (a * d 2 + c' * b 2 1) / Δ := ⟨_, rfl⟩
  have p0 : 0 < p := ep ▸ div_pos (add_pos (mul_pos a0 B12) (mul_pos f0 P)) Δ0
  have q0 : 0 < q := eq ▸ div_pos (add_pos (mul_pos a0 d2) (mul_pos f0 B21)) Δ0
  have ka : b 2 1 * p - d 1 * q = a := by
    rw [ep, eq]; field_simp; rw [eΔ]; ring
  have kf : -(d 2) * p + b 1 2 * q = c' := by
    rw [ep, eq]; field_simp; rw [eΔ]; ring
  obtain ⟨C, eC⟩ : ∃ C, C = b 2 3 * p + b 1 3 * q + (a + c' - 1) := ⟨_, rfl⟩
  have D2 := F.T.cj.D0
  have D1 := F.T.ci.D0
  have C0 : 0 < C := by
    have := mul_pos B23 p0
    have := mul_pos B13 q0
    have := S.h1
    have := S.h2
    have : 0 < a + c' - 1 := by
      have k : 0 < d 3 * (d 1 - t + (d 2 - t) - 1) := by
        rw [← ea, ← ec]
        by_contra h
        have := mul_le_mul_of_nonneg_left (le_of_not_gt (fun h' : 0 < a + c' - 1 => h (mul_pos d3 h'))) B31.le
        have := mul_pos d3 a0
        linarith
      rw [← ea, ← ec] at k
      exact pos_of_mul_pos_right k d3.le
    linarith
  have eD1 : D d b 1 2 3 = 1 - d 1 + b 1 2 + b 1 3 := rfl
  have eD2 : D d b 2 1 3 = 1 - d 2 + b 2 1 + b 2 3 := rfl
  have vec : V t = (p * D d b 2 1 3) • (x 6 - x 0) + (q * D d b 1 2 3) • (x 5 - x 0) - C • (x 3 - x 0) := by
    rw [mul_smul, mul_smul, F.T.cj.eq, F.T.ci.eq, eV, eC, ← ka, ← kf]
    simp only [yv, zv]; module
  have key := congrArg (fun z => ⟪V t, z⟫) vec
  simp only [inner_sub_right _ _ (C • _), inner_add_right, real_inner_smul_right] at key
  have hs : C < p * D d b 2 1 3 + q * D d b 1 2 3 := by
    have e : p * D d b 2 1 3 + q * D d b 1 2 3 - C = p + q + 1 := by
      rw [eD1, eD2, eC, ← ka, ← kf]; ring
    linarith
  have h := (Minimality.LevelOfACorner.diagonal (i := 6) (j := 3) (k := 5) (by decide) hO hN (A := p * D d b 2 1 3) (B := q * D d b 1 2 3) (C := C)
    (mul_pos p0 D2) (mul_pos q0 D1) C0 hs (by linear_combination -key)).1
  rwa [real_inner_comm] at h

/-! ### Limits of views -/

theorem limit {k : ℕ} {l : Fin (k + 3) → Fin 7} (inj : Function.Injective l) (hN : ¬ IsLocallyRupert (univ.image x)) (z : ℝ³) {t : ℝ}
    (h : ∀ᶠ R in 𝓝[>] t, HasOutline x (sv x j R) l ∧ ∀ i, 0 ≤
      MinimalityExtra.det3 (x (l (i + 1)) - x (l i)) (x (l (i + 2)) - x (l (i + 1))) (sv x j R) * MinimalityExtra.det3 (x (l (i + 1)) - x (l i)) (x (l (i +
          2)) - x (l (i + 1))) z) :
    0 ≤ ⟪sv x j t, z⟫ := by
  have c : Continuous fun R => sv x j R := by unfold sv; fun_prop
  exact (consecutiveCornersOfAnOutline 7 k x l inj hN z).2 _ (mem_closure_of_tendsto (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h)

/-! ### Turns in the coordinates of the edges from the hub -/

/-- The vector with the coordinates `p` with respect to `l`, `m`, `w`. -/
noncomputable def vec (x : Fin 7 → ℝ³) (p : Fin 3 → ℝ) : ℝ³ := p 0 • (x 1 - x 0) + p 1 • (x 2 - x 0) + p 2 • (x 3 - x 0)

/-- A linear function on the coordinates. -/
def ev3 (f p : Fin 3 → ℝ) : ℝ := f 0 * p 0 + f 1 * p 1 + f 2 * p 2

/-- The sign of a turn, from a linear function that is constant on the three corners. -/
theorem turn {p q r s f u z : Fin 3 → ℝ} {c : ℝ} (hp : ev3 f p = c) (hq : ev3 f q = c) (hr : ev3 f r = c)
    (hc : c = 1 ∨ c = 0 ∧ p = 0 ∧ ev3 f s = 1) (h : 0 ≤ ev3 f u * ev3 f z) :
    0 ≤ MinimalityExtra.det3 (vec x q - vec x p) (vec x r - vec x q) (vec x u) * MinimalityExtra.det3 (vec x q - vec x p) (vec x r - vec x q) (vec x z) := by
  have key : ∀ w : Fin 3 → ℝ, ∃ K : ℝ, ∀ v : Fin 3 → ℝ, v = w ∨ v = u ∨ v = z →
      MinimalityExtra.det3 (vec x q - vec x p) (vec x r - vec x q) (vec x v) = K * ev3 f v := by
    intro _
    rcases hc with rfl | ⟨rfl, rfl, hs⟩
    · refine ⟨MinimalityExtra.det3 (vec x p) (vec x q) (vec x r), fun v _ => ?_⟩
      have e : MinimalityExtra.det3 (vec x q - vec x p) (vec x r - vec x q) (vec x v) = MinimalityExtra.det3 (vec x p) (vec x q) (vec x r) * ev3 f v
          - (ev3 f p - 1) * MinimalityExtra.det3 (vec x q) (vec x r) (vec x v) - (ev3 f q - 1) * MinimalityExtra.det3 (vec x r) (vec x p) (vec x v)
          - (ev3 f r - 1) * MinimalityExtra.det3 (vec x p) (vec x q) (vec x v) := by
        simp only [vec, ev3, MinimalityExtra.det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e, hp, hq, hr]; ring
    · refine ⟨MinimalityExtra.det3 (vec x q) (vec x r) (vec x s), fun v _ => ?_⟩
      have e : MinimalityExtra.det3 (vec x q - vec x 0) (vec x r - vec x q) (vec x v) * ev3 f s = MinimalityExtra.det3 (vec x q) (vec x r) (vec x s) * ev3 f v
          - ev3 f q * MinimalityExtra.det3 (vec x r) (vec x s) (vec x v) + ev3 f r * MinimalityExtra.det3 (vec x q) (vec x s) (vec x v) := by
        simp only [vec, ev3, MinimalityExtra.det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
      rwa [hs, mul_one, hq, hr, zero_mul, zero_mul, sub_zero, add_zero] at e
  obtain ⟨K, k⟩ := key u
  rw [k u (Or.inl rfl), k z (Or.inr (Or.inr rfl)), show K * ev3 f u * (K * ev3 f z) = K ^ 2 * (ev3 f u * ev3 f z) by ring]
  exact mul_nonneg (sq_nonneg K) h

theorem inner_sv (p : Fin 3 → ℝ) : ⟪sv x j R, vec x p⟫ = p 0 * ht x j R 1 + p 1 * ht x j R 2 + p 2 * ht x j R 3 := by
  simp only [vec, inner_add_right, real_inner_smul_right, ht, real_inner_comm (sv x j R)]

/-- The coordinates of the view. -/
def cu (j R : ℝ) : Fin 3 → ℝ := ![-R, j, 1 - j + R]

theorem sv_vec (j R : ℝ) : sv x j R = vec x (cu j R) := by
  simp [sv, vec, cu, yv, zv]; module

end Minimality.TricappedSweep
