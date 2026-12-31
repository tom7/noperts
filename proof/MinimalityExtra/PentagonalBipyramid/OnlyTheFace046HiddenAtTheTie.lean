module

public import MinimalityExtra.TouchingChords
public import MinimalityExtra.PentagonalBipyramid.OnlyTheFace046HiddenInTheMirrorNumbering
public import MinimalityExtra.OddMove
public import MinimalityExtra.TwoViewsOnALine
public import MinimalityExtra.TwoParallelFaces
public import MinimalityExtra.PairOfOutlines
public import MinimalityExtra.QuadrilateralTwoSides
public import MinimalityExtra.PentagonalBipyramid.TwoSeenApexFaces

@[expose] public section

/-!
# Only the face `046` hidden, the tie `b = 1`, `J + c = 1`

Then `4 5` is parallel to the plane of `2 3 6`. Seen along `x 5 - x 4`, the vertex `1` is inside of the shadow of the other six (for `J + k < 1`), and
the solid is like two triangles in parallel planes: chords over their ends (`TouchingChords.of_chords`), a quadrilateral shadow next to this view, or a
row of the outline `4 5 1 6`.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.TouchingChords
open Minimality.CommonDepth (Hidden)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

namespace TieOneHidden

/-! ### Vectors -/

private theorem det3_comb (p e g : ℝ³) (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    det3 (a1 • p + a2 • e + a3 • g) (b1 • p + b2 • e + b3 • g) (c1 • p + c2 • e + c3 • g) =
      (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) * det3 p e g := by
  simp [det3]; ring

private theorem inner_cross_eq_det3 (a b v : ℝ³) : ⟪cross a b, v⟫ = det3 a b v := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

private theorem det3_cyc (a b c : ℝ³) : det3 a b c = det3 c a b := by simp [det3]; ring

private theorem det3_rep (a b : ℝ³) : det3 a b a = 0 ∧ det3 a b b = 0 := by
  constructor <;> simp [det3] <;> ring

/-- A vector that is orthogonal to three independent vectors is zero. -/
private theorem eq_zero_of_perp {t e g m : ℝ³} (h : det3 t e g ≠ 0) (mt : ⟪m, t⟫ = 0) (me : ⟪m, e⟫ = 0) (mg : ⟪m, g⟫ = 0) : m = 0 := by
  have key : ∀ i : Fin 3, det3 t e g * m i = 0 := fun i => by
    have : det3 t e g * m i = ⟪m, t⟫ * (cross e g) i + ⟪m, e⟫ * (cross g t) i + ⟪m, g⟫ * (cross t e) i := by
      simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      fin_cases i <;> simp <;> ring
    rw [this, mt, me, mg]; ring
  ext i
  simpa using (mul_eq_zero.1 (key i)).resolve_left h

private theorem triple_cross (g t : ℝ³) :
    cross (cross g t) (⟪t, t⟫ • g - ⟪t, g⟫ • t) = (⟪t, t⟫ * ⟪g, g⟫ - ⟪t, g⟫ ^ 2) • t := by
  rw [TouchingChords.real_inner_eq t t, TouchingChords.real_inner_eq g g, TouchingChords.real_inner_eq t g]
  ext i
  fin_cases i <;> simp [cross] <;> ring

private theorem cross_smul_left (s : ℝ) (a b : ℝ³) : cross (s • a) b = s • cross a b := by
  ext i; fin_cases i <;> simp [cross] <;> ring

private theorem gram_pos {t g : ℝ³} {e : ℝ³} (h : det3 t e g ≠ 0) : 0 < ⟪t, t⟫ * ⟪g, g⟫ - ⟪t, g⟫ ^ 2 := by
  have e1 : ⟪t, t⟫ * ⟪g, g⟫ - ⟪t, g⟫ ^ 2 = ⟪cross g t, cross g t⟫ := by
    simp only [TouchingChords.real_inner_eq]
    simp [cross]; ring
  rw [e1]
  refine real_inner_self_pos.2 fun h0 => h ?_
  have : ⟪cross g t, e⟫ = det3 t e g := by rw [inner_cross_eq_det3, det3_cyc, det3_cyc]
  rw [← this, h0, inner_zero_left]

/-! ### The seven points -/

/-- The seven points from the vertex `3`, in the basis `p`, `e`, `g`, for `b = 1` and `J + c = 1`. -/
private structure Coords (y : Fin 7 → ℝ³) (p e g : ℝ³) (a m i d f c k : ℝ) : Prop where
  h5 : y 5 - y 3 = p
  h4 : y 4 - y 3 = e
  h6 : y 6 - y 3 = g
  h0 : y 0 - y 3 = (1 - c) • p + c • e + k • g
  h1 : y 1 - y 3 = i • p - d • e + f • g
  h2 : y 2 - y 3 = a⁻¹ • p - a⁻¹ • e + (m / a) • g

private theorem image_all (y : Fin 7 → ℝ³) : ({y 3, y 6, y 2} ∪ {y 4, y 5, y 0}) ∪ {y 1} = univ.image y := by
  ext v
  simp [Fin.exists_fin_succ, eq_comm]
  tauto

/-! ### Chords and coplanar -/

private theorem chords_case {y : Fin 7 → ℝ³} {p e g : ℝ³} {a m i d f c k σ : ℝ} (C : Coords y p e g a m i d f c k) (hdet : det3 p e g ≠ 0)
    (a1 : 1 < a) (m0 : 0 < m) (am : m < a) (c0 : 0 < c) (c1 : c < 1) (k0 : 0 < k) (id0 : 0 < i - d) (id1 : i - d < 1)
    (f0 : 0 < f) (inside : f < 1 - (1 - k) * (i - d)) (hσ : σ = 1 ∨ σ = -1)
    (G : 0 < σ * ⟪p - e, g⟫) (XG : σ * ⟪p - e, e + (1 - c) • (p - e)⟫ < σ * ⟪p - e, g⟫)
    (kG : -(k * (σ * ⟪p - e, g⟫)) < σ * ⟪p - e, e + (1 - c) • (p - e)⟫) : IsLocallyRupert (univ.image y) := by
  obtain ⟨t, ht⟩ : ∃ t, t = p - e := ⟨_, rfl⟩
  rw [← ht] at G XG kG
  have pt : p = t + e := by rw [ht]; abel
  have dt : det3 t e g = det3 p e g := by rw [ht]; simp [det3]; ring
  have a0 : 0 < a := by linarith
  have σ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have σ2 : 0 < σ * σ := mul_self_pos.2 σ0
  set Δ := ⟪t, t⟫ * ⟪g, g⟫ - ⟪t, g⟫ ^ 2 with hΔ
  have Δ0 : 0 < Δ := gram_pos (e := e) (dt ▸ hdet)
  set n := σ • cross g t with hn
  set l := ⟪t, t⟫ • g - ⟪t, g⟫ • t with hl
  have cnl : cross n l = (σ * Δ) • t := by rw [hn, cross_smul_left, hl, triple_cross, smul_smul]
  have ng : ⟪n, g⟫ = 0 := by rw [hn, real_inner_smul_left, inner_cross_eq_det3, (det3_rep _ _).1, mul_zero]
  have nt : ⟪n, t⟫ = 0 := by rw [hn, real_inner_smul_left, inner_cross_eq_det3, (det3_rep _ _).2, mul_zero]
  set h := ⟪n, e⟫ with hh
  have h0' : h ≠ 0 := by
    rw [hh, hn, real_inner_smul_left, inner_cross_eq_det3]
    refine mul_ne_zero σ0 ?_
    rw [det3_cyc, det3_cyc, dt]; exact hdet
  have lt' : ⟪l, t⟫ = 0 := by
    rw [hl, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm t g]; ring
  have lg : ⟪l, g⟫ = Δ := by rw [hl, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hΔ]; ring
  set z := ⟪l, e⟫ with hz
  set D := y 3 with hD
  have v5 : y 5 = D + (t + e) := by rw [← pt, ← C.h5]; abel
  have v4 : y 4 = D + e := by rw [← C.h4]; abel
  have v6 : y 6 = D + g := by rw [← C.h6]; abel
  have v0 : y 0 = D + (e + (1 - c) • t + k • g) := by
    have : y 0 = D + ((1 - c) • p + c • e + k • g) := by rw [← C.h0]; abel
    rw [this, pt]; module
  have v2 : y 2 = D + (a⁻¹ • t + (m / a) • g) := by
    have : y 2 = D + (a⁻¹ • p - a⁻¹ • e + (m / a) • g) := by rw [← C.h2]; abel
    rw [this, pt]; module
  have v1 : y 1 = D + ((i - d) • e + i • t + f • g) := by
    have : y 1 = D + (i • p - d • e + f • g) := by rw [← C.h1]; abel
    rw [this, pt]; module
  set X := D + (e + (1 - c) • t) with hX
  set F : Finset ℝ³ := {y 3, y 6, y 2} with hF
  set Gs : Finset ℝ³ := {y 4, y 5, y 0} with hGs
  have inF : ∀ j, j ∈ ({y 3, y 6, y 2} : Finset ℝ³) → j ∈ convexHull ℝ (F : Set ℝ³) := fun j hj => subset_convexHull ℝ _ hj
  have inG : ∀ j, j ∈ ({y 4, y 5, y 0} : Finset ℝ³) → j ∈ convexHull ℝ (Gs : Set ℝ³) := fun j hj => subset_convexHull ℝ _ hj
  have Xhull : X ∈ convexHull ℝ (Gs : Set ℝ³) := by
    have e1 : X = c • y 4 + (1 - c) • y 5 := by rw [hX, v4, v5]; module
    rw [e1]
    exact (convex_convexHull ℝ _) (inG _ (by simp)) (inG _ (by simp)) c0.le (by linarith) (by ring)
  have nD : ∀ w, ⟪n, D + w⟫ = ⟪n, D⟫ + ⟪n, w⟫ := fun w => inner_add_right _ _ _
  have lD : ∀ w, ⟪l, D + w⟫ = ⟪l, D⟫ + ⟪l, w⟫ := fun w => inner_add_right _ _ _
  -- the depth between the chords
  obtain ⟨τ, t1, t2, t3, t4⟩ : ∃ τ : ℝ, 0 < τ ∧ σ * ⟪t, e + (1 - c) • t⟫ < τ ∧ τ < σ * ⟪t, g⟫ ∧
      τ < σ * ⟪t, e + (1 - c) • t⟫ + k * (σ * ⟪t, g⟫) := by
    have h1 : max 0 (σ * ⟪t, e + (1 - c) • t⟫) < min (σ * ⟪t, g⟫) (σ * ⟪t, e + (1 - c) • t⟫ + k * (σ * ⟪t, g⟫)) :=
      max_lt (lt_min G (by linarith)) (lt_min XG (by linarith [mul_pos k0 G]))
    obtain ⟨τ, l1, l2⟩ := exists_between h1
    exact ⟨τ, (le_max_left _ _).trans_lt l1, (le_max_right _ _).trans_lt l1, l2.trans_le (min_le_left _ _), l2.trans_le (min_le_right _ _)⟩
  have dv : ∀ w, ⟪cross n l, D + w⟫ = σ * Δ * ⟪t, D⟫ + Δ * (σ * ⟪t, w⟫) := fun w => by
    rw [cnl, real_inner_smul_left, inner_add_right]; ring
  have d0 : ⟪cross n l, D⟫ = σ * Δ * ⟪t, D⟫ := by rw [cnl, real_inner_smul_left]
  have ma0 : 0 < m / a := div_pos m0 a0
  have ma1 : m / a < 1 := (div_lt_one a0).2 am
  have lQ : ⟪l, y 6⟫ = ⟪l, D⟫ + Δ := by rw [v6, lD, lg]
  have lC : ⟪l, y 2⟫ = ⟪l, D⟫ + m / a * Δ := by
    rw [v2, lD, inner_add_right, real_inner_smul_right, real_inner_smul_right, lt', lg]; ring
  have lE : ⟪l, y 4⟫ = ⟪l, D⟫ + z := by rw [v4, lD]
  have lP : ⟪l, y 5⟫ = ⟪l, D⟫ + z := by rw [v5, lD, inner_add_right, lt', zero_add]
  have lA : ⟪l, y 0⟫ = ⟪l, D⟫ + z + k * Δ := by
    rw [v0, lD, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, lt', lg]; ring
  have lX : ⟪l, X⟫ = ⟪l, D⟫ + z := by rw [hX, lD, inner_add_right, real_inner_smul_right, lt', mul_zero, add_zero]
  have mC : m / a * Δ ≤ Δ := mul_le_of_le_one_left Δ0.le ma1.le
  have mC0 : 0 ≤ m / a * Δ := (mul_pos ma0 Δ0).le
  have kD : 0 < k * Δ := mul_pos k0 Δ0
  have ch : Chords F Gs n l (y 6) D (y 0) X ⟪n, D⟫ (⟪n, D⟫ + h) (σ * Δ * ⟪t, D⟫ + Δ * τ) := by
    refine
      { hF := ?_, hG := ?_, hnl := ?_, h1 := by rw [lQ]; linarith, h2 := by rw [lX, lA]; linarith,
        hp := inF _ (by simp), hq := inF _ (by simp [hD]), hr := inG _ (by simp), hs := Xhull, bF := ?_, bG := ?_,
        tp := ?_, tr := ?_, tq := ?_, ts := ?_ }
    · simp only [hF, forall_mem_insert, mem_singleton, forall_eq]
      refine ⟨by rw [← hD], by rw [v6, nD, ng, add_zero], ?_⟩
      rw [v2, nD, inner_add_right, real_inner_smul_right, real_inner_smul_right, nt, ng]; ring
    · simp only [hGs, forall_mem_insert, mem_singleton, forall_eq]
      refine ⟨by rw [v4, nD], by rw [v5, nD, inner_add_right, nt, zero_add], ?_⟩
      rw [v0, nD, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, nt, ng, mul_zero, mul_zero, add_zero,
        add_zero]
    · rw [hl, hn, real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_cross_eq_det3,
        inner_cross_eq_det3, (det3_rep _ _).1, (det3_rep _ _).2]; ring
    · simp only [hF, forall_mem_insert, mem_singleton, forall_eq]
      rw [lQ, lC, ← hD]
      exact ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩, by linarith, by linarith⟩
    · simp only [hGs, forall_mem_insert, mem_singleton, forall_eq]
      rw [lX, lA, lE, lP]
      exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩, by linarith, le_rfl⟩
    · rw [v6, dv]; linarith [mul_lt_mul_of_pos_left t3 Δ0]
    · rw [v0, dv, inner_add_right, real_inner_smul_right t g]
      have e1 : σ * (⟪t, e + (1 - c) • t⟫ + k * ⟪t, g⟫) = σ * ⟪t, e + (1 - c) • t⟫ + k * (σ * ⟪t, g⟫) := by ring
      rw [e1]; linarith [mul_lt_mul_of_pos_left t4 Δ0]
    · rw [d0]; linarith [mul_pos Δ0 t1]
    · rw [hX, dv]; linarith [mul_lt_mul_of_pos_left t2 Δ0]
  -- the plane through the chords
  have m0g : ⟪cross n g, g⟫ = 0 := by rw [inner_cross_eq_det3, (det3_rep _ _).2]
  have m0n : ⟪cross n g, n⟫ = 0 := by rw [inner_cross_eq_det3, (det3_rep _ _).1]
  have m0t : ⟪cross n g, t⟫ ≠ 0 := by
    have e1 : ⟪cross n g, t⟫ = σ * ⟪cross g t, cross g t⟫ := by
      rw [hn, cross_smul_left, real_inner_smul_left]
      congr 1
      simp only [TouchingChords.real_inner_eq]
      simp [cross]; ring
    have e2 : ⟪cross g t, cross g t⟫ = Δ := by
      rw [hΔ]
      simp only [TouchingChords.real_inner_eq]
      simp [cross]; ring
    rw [e1, e2]; exact mul_ne_zero σ0 Δ0.ne'
  obtain ⟨μ, μn, μg, μt, μV⟩ : ∃ μ : ℝ³, ⟪μ, n⟫ = 0 ∧ ⟪μ, g⟫ = 0 ∧ ⟪μ, t⟫ ≠ 0 ∧ ⟪μ, e + (1 - c) • t⟫ ≤ 0 := by
    rcases le_total ⟪cross n g, e + (1 - c) • t⟫ 0 with q | q
    · exact ⟨_, m0n, m0g, m0t, q⟩
    · refine ⟨-cross n g, ?_, ?_, ?_, ?_⟩ <;> rw [inner_neg_left]
      exacts [by rw [m0n, neg_zero], by rw [m0g, neg_zero], neg_ne_zero.2 m0t, neg_nonpos.2 q]
  have μD : ∀ w, ⟪μ, D + w⟫ = ⟪μ, D⟫ + ⟪μ, w⟫ := fun w => inner_add_right _ _ _
  have μX : ⟪μ, X⟫ = ⟪μ, D⟫ + ⟪μ, e + (1 - c) • t⟫ := by rw [hX, μD]
  have μA : ⟪μ, y 0⟫ = ⟪μ, D⟫ + ⟪μ, e + (1 - c) • t⟫ := by
    rw [v0, μD, inner_add_right, real_inner_smul_right μ g, μg, mul_zero, add_zero]
  have μQ : ⟪μ, y 6⟫ = ⟪μ, D⟫ := by rw [v6, μD, μg, add_zero]
  have hid : Hidden (F ∪ Gs) {y 1} (cross n l) := by
    intro v hv w w0 wd
    rw [mem_singleton] at hv
    subst hv
    have wt : ⟪w, t⟫ = 0 := by
      rw [cnl, real_inner_smul_right] at wd
      exact (mul_eq_zero.1 wd).resolve_left (mul_ne_zero σ0 Δ0.ne')
    -- the weights of `1` on `0`, `4`, `6`, `3`
    obtain ⟨lam, l0, l1, l2, l3⟩ : ∃ lam : ℝ, 0 < lam ∧ lam < i - d ∧ lam * k < f ∧ 0 < 1 - (i - d) - f + lam * k := by
      have h1 : max 0 ((i - d) + f - 1) < min (k * (i - d)) f :=
        max_lt (lt_min (mul_pos k0 id0) f0) (lt_min (by linarith) (by linarith))
      obtain ⟨q, q1, q2⟩ := exists_between h1
      have q0 : 0 < q := (le_max_left _ _).trans_lt q1
      have e1 : q / k * k = q := div_mul_cancel₀ _ k0.ne'
      refine ⟨q / k, div_pos q0 k0, (div_lt_iff₀ k0).2 ?_, ?_, ?_⟩
      · rw [mul_comm]; exact q2.trans_le (min_le_left _ _)
      · rw [e1]; exact q2.trans_le (min_le_right _ _)
      · rw [e1]; linarith [(le_max_right (0 : ℝ) ((i - d) + f - 1)).trans_lt q1]
    by_contra hc
    push Not at hc
    have wD : ∀ z, ⟪w, D + z⟫ = ⟪w, D⟫ + ⟪w, z⟫ := fun z => inner_add_right _ _ _
    have wB : ⟪w, y 1⟫ = ⟪w, D⟫ + ((i - d) * ⟪w, e⟫ + f * ⟪w, g⟫) := by
      rw [v1, wD, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, wt]; ring
    have cD := hc D (mem_union_left _ (by simp [hF, hD]))
    have cQ := hc (y 6) (mem_union_left _ (by simp [hF]))
    have cE := hc (y 4) (mem_union_right _ (by simp [hGs]))
    have cA := hc (y 0) (mem_union_right _ (by simp [hGs]))
    have wA : ⟪w, y 0⟫ = ⟪w, D⟫ + (⟪w, e⟫ + k * ⟪w, g⟫) := by
      rw [v0, wD, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, wt]; ring
    rw [wB] at cD cQ cE cA
    rw [wA] at cA
    rw [v6, wD] at cQ
    rw [v4, wD] at cE
    set E := ⟪w, e⟫ with hE
    set Q := ⟪w, g⟫ with hQ
    set β := (i - d) * E + f * Q with hβ
    have sum : lam * (β - (E + k * Q)) + (i - d - lam) * (β - E) + (f - lam * k) * (β - Q) + (1 - (i - d) - f + lam * k) * β = 0 := by
      rw [hβ]; ring
    have p1 := mul_nonneg l0.le (show 0 ≤ β - (E + k * Q) by linarith)
    have p2 := mul_nonneg (sub_pos.2 l1).le (show 0 ≤ β - E by linarith)
    have p3 := mul_nonneg (sub_pos.2 l2).le (show 0 ≤ β - Q by linarith)
    have p4 := mul_nonneg l3.le (show 0 ≤ β by linarith)
    have b0 : β = 0 := (mul_eq_zero.1 (show (1 - (i - d) - f + lam * k) * β = 0 by linarith)).resolve_left l3.ne'
    have Ee : β - E = 0 := (mul_eq_zero.1 (show (i - d - lam) * (β - E) = 0 by linarith)).resolve_left (sub_pos.2 l1).ne'
    have Qq : β - Q = 0 := (mul_eq_zero.1 (show (f - lam * k) * (β - Q) = 0 by linarith)).resolve_left (sub_pos.2 l2).ne'
    exact w0 (eq_zero_of_perp (dt ▸ hdet) wt (by rw [← hE]; linarith) (by rw [← hQ]; linarith))
  rw [← image_all y]
  refine TouchingChords.of_chords (m := μ) (c := ⟪μ, D⟫ + ⟪μ, e + (1 - c) • t⟫ / 2) (by simpa using h0') ch μn
    (by rw [μQ]; linarith) (by linarith) (by rw [μA]; linarith) (by rw [μX]; linarith) ?_ hid
  by_cases q : ⟪μ, e + (1 - c) • t⟫ = 0
  · refine ⟨y 2, mem_union_left _ (by simp), fun hc => ?_⟩
    rw [q, v2, μD, inner_add_right, real_inner_smul_right, real_inner_smul_right, μg] at hc
    exact mul_ne_zero (inv_ne_zero a0.ne') μt (by linarith)
  · refine ⟨D, mem_union_left _ (by simp [hD]), fun hc => q ?_⟩
    linarith

/-! ### The quadrilateral next to the view -/

private theorem ev_neg {f : ℝ → ℝ} (hf : Continuous f) (h : f 0 < 0) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), f δ < 0 :=
  (hf.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

private theorem quad_case {y : Fin 7 → ℝ³} {p e g : ℝ³} {a m i d f c k σ s : ℝ} (C : Coords y p e g a m i d f c k) (hdet : det3 p e g ≠ 0)
    (hci : ConvexIndependent ℝ ((↑) : (univ.image y) → ℝ³))
    (a1 : 1 < a) (m0 : 0 < m) (am : m < a) (c0 : 0 < c) (c1 : c < 1) (k0 : 0 < k) (id0 : 0 < i - d) (id1 : i - d < 1)
    (f0 : 0 < f) (inside : f < 1 - (1 - k) * (i - d)) (hs : s = 1 ∨ s = -1)
    (right : 0 < σ * (⟪p - e, e + (1 - c) • (p - e)⟫ - (1 - k) * ⟪p - e, g⟫))
    (leftP : s = 1 → 0 < σ * ⟪p - e, p⟫) (leftE : s = -1 → 0 < σ * ⟪p - e, e⟫) : IsLocallyRupert (univ.image y) := by
  obtain ⟨t, ht⟩ : ∃ t, t = p - e := ⟨_, rfl⟩
  rw [← ht] at right leftP leftE
  have pt : p = t + e := by rw [ht]; abel
  have dt : det3 t e g = det3 p e g := by rw [ht]; simp [det3]; ring
  have a0 : 0 < a := by linarith
  have s2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = det3 t e g := ⟨_, rfl⟩
  have Δ0 : Δ ≠ 0 := by rw [hΔ, dt]; exact hdet
  -- the coordinates
  obtain ⟨nH, hnH⟩ : ∃ n, n = Δ⁻¹ • cross g t := ⟨_, rfl⟩
  obtain ⟨nG, hnG⟩ : ∃ n, n = Δ⁻¹ • cross t e := ⟨_, rfl⟩
  obtain ⟨nT, hnT⟩ : ∃ n, n = Δ⁻¹ • cross e g := ⟨_, rfl⟩
  have coord : ∀ α β γ : ℝ, ⟪nH, α • e + β • g + γ • t⟫ = α ∧ ⟪nG, α • e + β • g + γ • t⟫ = β ∧ ⟪nT, α • e + β • g + γ • t⟫ = γ := by
    intro α β γ
    have key : ∀ (u v : ℝ³), ⟪Δ⁻¹ • cross u v, α • e + β • g + γ • t⟫ = Δ⁻¹ * (α * det3 u v e + β * det3 u v g + γ * det3 u v t) := by
      intro u v
      rw [real_inner_smul_left, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        inner_cross_eq_det3, inner_cross_eq_det3, inner_cross_eq_det3]
    have d1 : det3 g t e = Δ := by rw [hΔ]; simp [det3]; ring
    have d2 : det3 t e g = Δ := hΔ.symm
    have d3 : det3 e g t = Δ := by rw [hΔ]; simp [det3]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hnH, key, d1, (det3_rep g t).1, (det3_rep g t).2]; field_simp; ring
    · rw [hnG, key, d2, (det3_rep t e).1, (det3_rep t e).2]; field_simp; ring
    · rw [hnT, key, d3, (det3_rep e g).1, (det3_rep e g).2]; field_simp; ring
  set D := y 3 with hD
  have x5 : y 5 - D = (1 : ℝ) • e + (0 : ℝ) • g + (1 : ℝ) • t := by rw [C.h5, pt]; module
  have x4 : y 4 - D = (1 : ℝ) • e + (0 : ℝ) • g + (0 : ℝ) • t := by rw [C.h4]; module
  have x6 : y 6 - D = (0 : ℝ) • e + (1 : ℝ) • g + (0 : ℝ) • t := by rw [C.h6]; module
  have x3 : y 3 - D = (0 : ℝ) • e + (0 : ℝ) • g + (0 : ℝ) • t := by rw [← hD]; module
  have x0 : y 0 - D = (1 : ℝ) • e + k • g + (1 - c) • t := by rw [C.h0, pt]; module
  have x1 : y 1 - D = (i - d) • e + f • g + i • t := by rw [C.h1, pt]; module
  have x2 : y 2 - D = (0 : ℝ) • e + (m / a) • g + a⁻¹ • t := by rw [C.h2, pt]; module
  have ma0 : 0 < m / a := div_pos m0 a0
  have ma1 : m / a < 1 := (div_lt_one a0).2 am
  have ai : 0 < a⁻¹ := inv_pos.2 a0
  -- a small turn
  have rgt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), -(σ * ⟪t + (s * δ) • g, y 0 - y 6⟫) < 0 := by
    refine ev_neg (by fun_prop) ?_
    have : y 0 - y 6 = e + (1 - c) • t + (k - 1) • g := by
      rw [← sub_sub_sub_cancel_right (y 0) (y 6) D, x0, x6]; module
    simp only [mul_zero, zero_smul, add_zero, this, neg_lt_zero]
    rw [inner_add_right, real_inner_smul_right t g]
    linear_combination right
  have lft : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (s = 1 → -(σ * ⟪t + (s * δ) • g, y 5 - D⟫) < 0) ∧ (s = -1 → -(σ * ⟪t + (s * δ) • g, y 4 - D⟫) < 0) := by
    rcases hs with h | h
    · have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), -(σ * ⟪t + (s * δ) • g, y 5 - D⟫) < 0 := by
        refine ev_neg (by fun_prop) ?_
        simp only [mul_zero, zero_smul, add_zero, neg_lt_zero]
        rw [show y 5 - D = p from C.h5]
        exact leftP h
      exact this.mono fun δ q => ⟨fun _ => q, fun r => by rw [h] at r; norm_num at r⟩
    · have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), -(σ * ⟪t + (s * δ) • g, y 4 - D⟫) < 0 := by
        refine ev_neg (by fun_prop) ?_
        simp only [mul_zero, zero_smul, add_zero, neg_lt_zero]
        rw [show y 4 - D = e from C.h4]
        exact leftE h
      exact this.mono fun δ q => ⟨fun r => by rw [h] at r; norm_num at r, fun _ => q⟩
  obtain ⟨δ, ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩, hδ⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ - k < 0 ∧ δ - m < 0 ∧ δ - (a - m) < 0 ∧ f - s * δ * i - 1 - (i - d) * (k - s * δ * (1 - c) - 1) < 0 ∧ s * δ * i - f < 0 ∧
      δ - f < 0 ∧ -(σ * ⟪t + (s * δ) • g, y 0 - y 6⟫) < 0 ∧
      ((s = 1 → -(σ * ⟪t + (s * δ) • g, y 5 - D⟫) < 0) ∧ (s = -1 → -(σ * ⟪t + (s * δ) • g, y 4 - D⟫) < 0)) from by
    refine (ev_neg (by fun_prop) (by linarith)).and ((ev_neg (by fun_prop) (by linarith)).and ((ev_neg (by fun_prop) (by linarith)).and
      ((ev_neg (by fun_prop) ?_).and ((ev_neg (by fun_prop) (by simpa using f0)).and ((ev_neg (by fun_prop) (by linarith)).and
      (rgt.and lft))))))
    simp only [mul_zero, zero_mul, sub_zero]; linarith).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hδ : 0 < δ := hδ
  obtain ⟨ε, hε⟩ : ∃ ε, ε = s * δ := ⟨_, rfl⟩
  rw [← hε] at q4 q5 q7 q8
  have εb : -δ ≤ ε ∧ ε ≤ δ := by
    rcases hs with h | h <;> rw [hε, h] <;> constructor <;> linarith
  have εk : ε * (1 - c) ≤ δ ∧ -δ ≤ ε * (1 - c) := by
    have h1 := mul_le_mul_of_nonneg_right εb.2 (sub_pos.2 c1).le
    have h2 := mul_le_mul_of_nonneg_right εb.1 (sub_pos.2 c1).le
    have h3 := mul_le_mul_of_nonneg_left (show 1 - c ≤ 1 by linarith) hδ.le
    constructor <;> linarith
  have εc : ε * c ≤ δ ∧ -δ ≤ ε * c := by
    have h1 := mul_le_mul_of_nonneg_right εb.2 c0.le
    have h2 := mul_le_mul_of_nonneg_right εb.1 c0.le
    have h3 := mul_le_mul_of_nonneg_left c1.le hδ.le
    constructor <;> linarith
  obtain ⟨lam, hlam, lam0, lamP⟩ : ∃ lam : ℝ, lam = min 0 (-ε) ∧ lam ≤ 0 ∧ lam + ε ≤ 0 :=
    ⟨_, rfl, min_le_left _ _, by linarith [min_le_right (0 : ℝ) (-ε)]⟩
  -- the four planes
  set A : ℝ³ → ℝ → (ℝ³ →ᵃ[ℝ] ℝ) := fun v r => ParallelFaces.aff v (r - ⟪v, D⟫) with hA
  have Av : ∀ v r w, A v r w = ⟪v, w - D⟫ + r := fun v r w => by
    simp only [hA, ParallelFaces.aff_apply, inner_sub_right]; ring
  set φ := A (-nH) 0 with hφ
  set ψ := A nH (-1) with hψ
  set α := A (nG - ε • nT - (k - ε * (1 - c) - 1) • nH) (-1) with hα
  set β := A (lam • nH - nG + ε • nT) 0 with hβ
  have val : ∀ w (P Q R : ℝ), w - D = P • e + Q • g + R • t →
      φ w = -P ∧ ψ w = P - 1 ∧ α w = Q - ε * R - 1 - P * (k - ε * (1 - c) - 1) ∧ β w = P * lam - Q + ε * R := by
    intro w P Q R h
    obtain ⟨c1, c2, c3⟩ := coord P Q R
    rw [← h] at c1 c2 c3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hφ, Av, inner_neg_left, c1, add_zero]
    · rw [hψ, Av, c1]; ring
    · rw [hα, Av, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, c1, c2, c3]; ring
    · rw [hβ, Av, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, c1, c2, c3]; ring
  obtain ⟨D1, D2, D3, D4⟩ := val _ _ _ _ x3
  obtain ⟨Q1, Q2, Q3, Q4⟩ := val _ _ _ _ x6
  obtain ⟨E1, E2, E3, E4⟩ := val _ _ _ _ x4
  obtain ⟨P1, P2, P3, P4⟩ := val _ _ _ _ x5
  obtain ⟨A1, A2, A3, A4⟩ := val _ _ _ _ x0
  obtain ⟨B1, B2, B3, B4⟩ := val _ _ _ _ x1
  obtain ⟨C1, C2, C3, C4⟩ := val _ _ _ _ x2
  have D30 : α D < 0 := by rw [hD, D3]; linarith
  have D40 : β D = 0 := by rw [hD, D4]; ring
  have Q30 : α (y 6) = 0 := by rw [Q3]; ring
  have Q40 : β (y 6) < 0 := by rw [Q4]; linarith
  have E30 : α (y 4) < 0 := by rw [E3]; linarith only [q1, εk.1]
  have E40 : β (y 4) = lam := by rw [E4]; ring
  have P30 : α (y 5) < 0 := by rw [P3]; linarith only [q1, εc.2]
  have P40 : β (y 5) = lam + ε := by rw [P4]; ring
  have A30 : α (y 0) = 0 := by rw [A3]; ring
  have A40 : β (y 0) < 0 := by rw [A4]; linarith only [lam0, q1, εk.1]
  have B30 : α (y 1) < 0 := by
    rw [B3]; linarith only [q4]
  have B40 : β (y 1) < 0 := by
    rw [B4]
    have := mul_nonpos_of_nonneg_of_nonpos id0.le lam0
    linarith only [this, q5]
  have C30 : α (y 2) < 0 := by
    rw [C3, show m / a - ε * a⁻¹ - 1 - 0 * (k - ε * (1 - c) - 1) = (m - a - ε) * a⁻¹ by field_simp; ring]
    exact mul_neg_of_neg_of_pos (by linarith only [q3, εb.1]) ai
  have C40 : β (y 2) < 0 := by
    rw [C4, show 0 * lam - m / a + ε * a⁻¹ = (ε - m) * a⁻¹ by ring]
    exact mul_neg_of_neg_of_pos (by linarith only [q2, εb.2]) ai
  have all : ∀ {P : ℝ³ → Prop}, P D → P (y 0) → P (y 1) → P (y 2) → P (y 4) → P (y 5) → P (y 6) → ∀ v ∈ univ.image y, P v := by
    intro P h3 h0 h1 h2 h4 h5 h6 v hv
    obtain ⟨j, -, rfl⟩ := mem_image.1 hv
    fin_cases j <;> assumption
  have mem : ∀ j, y j ∈ univ.image y := fun j => mem_image_of_mem y (mem_univ j)
  have dir : ∀ P Q R : ℝ, P • e + Q • g + R • t = t + ε • g → P = 0 ∧ Q = ε ∧ R = 1 := by
    intro P Q R h
    have h' : t + ε • g = (0 : ℝ) • e + ε • g + (1 : ℝ) • t := by module
    obtain ⟨c1, c2, c3⟩ := coord P Q R
    obtain ⟨d1, d2, d3⟩ := coord 0 ε 1
    rw [h, h'] at c1 c2 c3
    exact ⟨c1.symm.trans d1, c2.symm.trans d2, c3.symm.trans d3⟩
  have perp : ⟪nH, t + ε • g⟫ = 0 ∧ ⟪nG, t + ε • g⟫ = ε ∧ ⟪nT, t + ε • g⟫ = 1 := by
    have h' : t + ε • g = (0 : ℝ) • e + ε • g + (1 : ℝ) • t := by module
    rw [h']; exact coord 0 ε 1
  obtain ⟨p1, p2, p3⟩ := perp
  have lin : ∀ v r, (A v r).linear (-σ • (t + ε • g)) = -σ * ⟪v, t + ε • g⟫ := fun v r => by
    simp only [hA, ParallelFaces.aff_linear, real_inner_smul_right]
  have depth : ∀ u w : ℝ³, 0 < σ * ⟪t + ε • g, w - u⟫ → ⟪w, -σ • (t + ε • g)⟫ < ⟪u, -σ • (t + ε • g)⟫ := by
    intro u w h
    rw [inner_sub_right, real_inner_comm w, real_inner_comm u] at h
    rw [real_inner_smul_right, real_inner_smul_right]
    linarith only [h]
  refine twoSidesOfAQuadrilateralShadowIsLocallyRupert (univ.image y) φ ψ α β (-σ • (t + ε • g)) hci
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hφ, lin, inner_neg_left, p1]; ring
  · rw [hψ, lin, p1]; ring
  · rw [hα, lin, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, p1, p2, p3]; ring
  · rw [hβ, lin, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, p1, p2, p3]; ring
  · refine all ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨by rw [hD, D1]; norm_num, by rw [hD, D2]; norm_num, D30.le, D40.le⟩
    · exact ⟨by rw [A1]; norm_num, by rw [A2]; norm_num, A30.le, A40.le⟩
    · exact ⟨by rw [B1]; linarith, by rw [B2]; linarith only [id1], B30.le, B40.le⟩
    · exact ⟨by rw [C1]; norm_num, by rw [C2]; norm_num, C30.le, C40.le⟩
    · exact ⟨by rw [E1]; norm_num, by rw [E2]; norm_num, E30.le, by rw [E40]; exact lam0⟩
    · exact ⟨by rw [P1]; norm_num, by rw [P2]; norm_num, P30.le, by rw [P40]; exact lamP⟩
    · exact ⟨by rw [Q1]; norm_num, by rw [Q2]; norm_num, Q30.le, Q40.le⟩
  · intro v _
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : φ v + ψ v = -1 := by rw [hφ, hψ, Av, Av, inner_neg_left]; ring
      linarith only [this, h.1, h.2]
    · revert h
      refine all (P := fun v => α v = 0 ∧ β v = 0 → False) ?_ ?_ ?_ ?_ ?_ ?_ ?_ v ‹_›
      exacts [fun h => D30.ne h.1, fun h => A40.ne h.2, fun h => B30.ne h.1, fun h => C30.ne h.1, fun h => E30.ne h.1,
        fun h => P30.ne h.1, fun h => Q40.ne h.2]
  · refine all (P := fun v => α v = 0 ∨ β v = 0 → φ v = 0 ∨ ψ v = 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact fun _ => .inl (by rw [hD, D1]; norm_num)
    · exact fun _ => .inr (by rw [A2]; norm_num)
    · exact fun h => (h.elim B30.ne B40.ne).elim
    · exact fun h => (h.elim C30.ne C40.ne).elim
    · exact fun _ => .inr (by rw [E2]; norm_num)
    · exact fun _ => .inr (by rw [P2]; norm_num)
    · exact fun _ => .inl (by rw [Q1]; norm_num)
  · exact ⟨y 6, mem 6, by rw [Q1]; norm_num, Q30⟩
  · exact ⟨D, mem 3, by rw [hD, D1]; norm_num, D40⟩
  · exact ⟨y 0, mem 0, by rw [A2]; norm_num, A30⟩
  · rcases hs with h | h
    · have l0 : lam + ε = 0 := by
        have : ε = δ := by rw [hε, h, one_mul]
        rw [hlam, min_eq_right (by linarith)]; ring
      exact ⟨y 5, mem 5, by rw [P2]; norm_num, by rw [P40, l0]⟩
    · have l0 : lam = 0 := by
        have : ε = -δ := by rw [hε, h]; ring
        rw [hlam, min_eq_left (by linarith)]
      exact ⟨y 4, mem 4, by rw [E2]; norm_num, by rw [E40, l0]⟩
  · intro u hu w hw hu0 hw0 hend
    refine depth u w ?_
    have U0 : ∀ v ∈ univ.image y, φ v = 0 → α v = 0 → v = y 6 := by
      refine all ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact fun _ h => absurd h D30.ne
      · exact fun h _ => by rw [A1] at h; norm_num at h
      · exact fun _ h => absurd h B30.ne
      · exact fun _ h => absurd h C30.ne
      · exact fun _ h => absurd h E30.ne
      · exact fun _ h => absurd h P30.ne
      · exact fun _ _ => rfl
    have U1 : ∀ v ∈ univ.image y, ψ v = 0 → α v = 0 → v = y 0 := by
      refine all ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact fun _ h => absurd h D30.ne
      · exact fun _ _ => rfl
      · exact fun _ h => absurd h B30.ne
      · exact fun _ h => absurd h C30.ne
      · exact fun _ h => absurd h E30.ne
      · exact fun _ h => absurd h P30.ne
      · exact fun h _ => by rw [Q2] at h; norm_num at h
    have U2 : ∀ v ∈ univ.image y, φ v = 0 → β v = 0 → v = D := by
      refine all ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact fun _ _ => rfl
      · exact fun _ h => absurd h A40.ne
      · exact fun _ h => absurd h B40.ne
      · exact fun _ h => absurd h C40.ne
      · exact fun h _ => by rw [E1] at h; norm_num at h
      · exact fun h _ => by rw [P1] at h; norm_num at h
      · exact fun _ h => absurd h Q40.ne
    have U3 : ∀ v ∈ univ.image y, ψ v = 0 → β v = 0 → 0 < σ * ⟪t + ε • g, v - D⟫ := by
      refine all ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact fun h _ => by rw [hD, D2] at h; norm_num at h
      · exact fun _ h => absurd h A40.ne
      · exact fun _ h => absurd h B40.ne
      · exact fun _ h => absurd h C40.ne
      · intro _ h
        rcases hs with r | r
        · have : ε = δ := by rw [hε, r, one_mul]
          rw [E40, hlam, min_eq_right (by linarith)] at h
          exact absurd h (by linarith)
        · linarith only [q8.2 r]
      · intro _ h
        rcases hs with r | r
        · linarith only [q8.1 r]
        · have : ε = -δ := by rw [hε, r]; ring
          rw [P40, hlam, min_eq_left (by linarith)] at h
          exact absurd h (by linarith)
      · exact fun _ h => absurd h Q40.ne
    rcases hend with ⟨au, aw⟩ | ⟨bu, bw⟩
    · rw [U0 u hu hu0 au, U1 w hw hw0 aw]; linarith only [q7]
    · rw [U2 u hu hu0 bu]; exact U3 w hw hw0 bw

/-! ### `v < 0` -/

/-- The vertex `2` sees the face `126` from the inner side. Only the face `126` is used. -/
private theorem v_neg (R : N.Ring x U V) (L : N.Label) (b1 : N.b = 1) (Jc : N.J + N.c = 1) (Jm : N.J * N.m < N.k) (a1 : 1 < N.a)
    (u : (1 - N.i) * N.m < N.f * (N.a - 1)) (fi : 1 - N.i ≤ N.f) : 1 - N.f < N.i * (N.a - N.m) := by
  have q0 : 0 < ⟪V 1, x 6 - x 3⟫ := by
    have := (R.b1 6 (by decide) 3).2 (by decide)
    rw [inner_sub_right]; linarith
  have C := (R.b1 6 (by decide) 2).1 (by decide)
  have B := (R.b1 6 (by decide) 1).1 (by decide)
  have A := (R.b1 6 (by decide) 0).2 (by decide)
  have d : ∀ j, ⟪V 1, x j - x 3⟫ = ⟪V 1, x j⟫ - ⟪V 1, x 3⟫ := fun j => inner_sub_right _ _ _
  have hm := congrArg (fun z => ⟪V 1, z⟫) R.hm
  have hA := congrArg (fun z => ⟪V 1, z⟫) R.hA
  have hB := congrArg (fun z => ⟪V 1, z⟫) R.hB
  rw [inner_sub_right (V 1) (_ + _)] at hm
  rw [inner_add_right, inner_sub_right (V 1) (N.i • _)] at hB
  simp only [b1, one_smul, inner_add_right, real_inner_smul_right] at hm hA hB
  set q := ⟪V 1, x 6 - x 3⟫ with hq
  obtain ⟨P, hP⟩ : ∃ P, P * q = ⟪V 1, x 5 - x 3⟫ := ⟨_, div_mul_cancel₀ _ q0.ne'⟩
  obtain ⟨E, hE⟩ : ∃ E, E * q = ⟪V 1, x 4 - x 3⟫ := ⟨_, div_mul_cancel₀ _ q0.ne'⟩
  have c2 : ⟪V 1, x 2 - x 3⟫ = q := by rw [hq, d, d, C]
  have c1 : ⟪V 1, x 1 - x 3⟫ = q := by rw [hq, d, d, B]
  have c0 : ⟪V 1, x 0 - x 3⟫ < q := by rw [hq, d, d]; linarith
  have eS : P - E = N.a - N.m := by
    refine mul_right_cancel₀ q0.ne' ?_
    rw [sub_mul, hP, hE, hm, c2]; ring
  have eB : N.i * P - N.d * E + N.f = 1 := by
    refine mul_right_cancel₀ q0.ne' ?_
    rw [add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, hP, hE, ← hB, c1]
  have eA : N.J * P + N.c * E + N.k < 1 := by
    refine lt_of_mul_lt_mul_right (a := q) ?_ q0.le
    rw [add_mul, add_mul, one_mul, mul_assoc, mul_assoc, hP, hE, ← hA]; exact c0
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have id0 : 0 < N.i - N.d := by
    have := L.di
    rw [b1, mul_one] at this
    linarith
  by_contra hv
  rw [← eS] at hv
  have hP' : P = E + (N.a - N.m) := by linarith
  have E0 : 0 ≤ E := by
    have h : E * (N.i - N.d) = 1 - N.f - N.i * (P - E) := by linear_combination eB
    exact nonneg_of_mul_nonneg_left (by rw [h]; linarith) id0
  have JS : N.J * (N.a - N.m) + N.k < 1 := by
    have h : N.J * P + N.c * E = N.J * (N.a - N.m) + E := by rw [hP', show N.c = 1 - N.J by linarith]; ring
    linarith
  have Ja : N.J * N.a < 1 := by linarith
  have ia : N.i * N.a < 1 := (mul_lt_mul_of_pos_right L.iJ (by linarith)).trans Ja
  have fS : N.f ≤ 1 - N.i * (N.a - N.m) := by
    have := mul_nonneg id0.le E0
    have h : (N.i - N.d) * E = 1 - N.f - N.i * (N.a - N.m) := by rw [← eS]; linear_combination eB
    linarith
  have h1 : (1 - N.i) * N.m < (1 - N.i * (N.a - N.m)) * (N.a - 1) := u.trans_le (mul_le_mul_of_nonneg_right fS (by linarith))
  have h2 : 0 < (1 - (N.a - N.m)) * (N.i * N.a - 1) := by
    have e : (1 - (N.a - N.m)) * (N.i * N.a - 1) = (1 - N.i * (N.a - N.m)) * (N.a - 1) - (1 - N.i) * N.m := by ring
    linarith
  have S1 : 1 < N.a - N.m := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - (N.a - N.m) by linarith) (show N.i * N.a - 1 ≤ 0 by linarith)
    linarith
  have := mul_lt_mul_of_pos_left S1 L.i0
  linarith

/-! ### Level: a row of the outline `4 5 1 6` -/

set_option linter.unusedSimpArgs false in
private theorem row {y : Fin 7 → ℝ³} {p e g : ℝ³} {a m i d f c k : ℝ} (C : Coords y p e g a m i d f c k) (hdet : det3 p e g ≠ 0)
    (nr : ¬ IsLocallyRupert (univ.image y)) (a1 : 1 < a) (m0 : 0 < m) (c0 : 0 < c) (k0 : 0 < k) (i0 : 0 < i) (f0 : 0 < f)
    (sf : 1 < i + f) (e' : i + f < 1 + d) (AB : (1 - i) * k < c * f) (u : (1 - i) * m < f * (a - 1))
    (AQ : (1 - f) * (1 - c) < i * (1 - k)) (v : 1 - f < i * (a - m)) (c1' : c < 1) : 0 ≤ ⟪e, p - e⟫ := by
  have a0 : 0 < a := by linarith
  set r : Fin (1 + 3) → Fin 7 := ![4, 5, 1, 6] with hr
  have inj : Function.Injective r := by rw [hr]; decide
  have H := (consecutiveCornersOfAnOutline 7 1 y r inj nr (p - e)).2
  set D := y 3 with hD
  have comb : ∀ j, ∃ P Q R : ℝ, y j - D = P • p + Q • e + R • g ∧
      (P, Q, R) = ![((1 - c), c, k), (i, -d, f), (a⁻¹, -a⁻¹, m / a), (0, 0, 0), (0, 1, 0), (1, 0, 0), (0, 0, 1)] j := by
    intro j
    fin_cases j
    · exact ⟨_, _, _, C.h0, rfl⟩
    · exact ⟨i, -d, f, by rw [show (⟨1, by decide⟩ : Fin 7) = 1 from rfl, C.h1]; module, rfl⟩
    · exact ⟨a⁻¹, -a⁻¹, m / a, by rw [show (⟨2, by decide⟩ : Fin 7) = 2 from rfl, C.h2]; module, rfl⟩
    · exact ⟨0, 0, 0, by rw [show (⟨3, by decide⟩ : Fin 7) = 3 from rfl, ← hD]; module, rfl⟩
    · exact ⟨0, 1, 0, by rw [show (⟨4, by decide⟩ : Fin 7) = 4 from rfl, C.h4]; module, rfl⟩
    · exact ⟨1, 0, 0, by rw [show (⟨5, by decide⟩ : Fin 7) = 5 from rfl, C.h5]; module, rfl⟩
    · exact ⟨0, 0, 1, by rw [show (⟨6, by decide⟩ : Fin 7) = 6 from rfl, C.h6]; module, rfl⟩
  have diff : ∀ (j l : Fin 7) (P Q R P' Q' R' : ℝ), y j - D = P • p + Q • e + R • g → y l - D = P' • p + Q' • e + R' • g →
      y j - y l = (P - P') • p + (Q - Q') • e + (R - R') • g := by
    intro j l P Q R P' Q' R' h1 h2
    rw [← sub_sub_sub_cancel_right (y j) (y l) D, h1, h2]; module
  have h0 : y 0 - D = (1 - c) • p + c • e + k • g := C.h0
  have h1 : y 1 - D = i • p + (-d) • e + f • g := by rw [C.h1]; module
  have h2 : y 2 - D = a⁻¹ • p + (-a⁻¹) • e + (m / a) • g := by rw [C.h2]; module
  have h3 : y 3 - D = (0 : ℝ) • p + (0 : ℝ) • e + (0 : ℝ) • g := by rw [← hD]; module
  have h4 : y 4 - D = (0 : ℝ) • p + (1 : ℝ) • e + (0 : ℝ) • g := by rw [C.h4]; module
  have h5 : y 5 - D = (1 : ℝ) • p + (0 : ℝ) • e + (0 : ℝ) • g := by rw [C.h5]; module
  have h6 : y 6 - D = (0 : ℝ) • p + (0 : ℝ) • e + (1 : ℝ) • g := by rw [C.h6]; module
  have s0 : y 5 - y 4 = (1 : ℝ) • p + (-1 : ℝ) • e + (0 : ℝ) • g := by
    rw [diff _ _ _ _ _ _ _ _ h5 h4]; module
  have s1 : y 1 - y 5 = (i - 1) • p + (-d) • e + f • g := by rw [diff _ _ _ _ _ _ _ _ h1 h5]; module
  have s2 : y 6 - y 1 = (-i) • p + d • e + (1 - f) • g := by rw [diff _ _ _ _ _ _ _ _ h6 h1]; module
  have s3 : y 4 - y 6 = (0 : ℝ) • p + (1 : ℝ) • e + (-1 : ℝ) • g := by rw [diff _ _ _ _ _ _ _ _ h4 h6]; module
  set Δ := det3 p e g with hΔ
  have Δ2 : 0 < Δ * Δ := mul_self_pos.2 hdet
  have et : p - e = (1 : ℝ) • p + (-1 : ℝ) • e + (0 : ℝ) • g := by module
  -- the view
  set w : ℝ → ℝ³ := fun ε => ε • p + (1 : ℝ) • e + ε • g with hw
  -- one side of the outline
  have side : ∀ (ε : ℝ) (j l : Fin 7) (s1 s2 s3 v1 v2 v3 : ℝ) (sv : ℝ³), sv = s1 • p + s2 • e + s3 • g →
      y j - y l = v1 • p + v2 • e + v3 • g →
      s1 * (v2 * ε - v3 * 1) - s2 * (v1 * ε - v3 * ε) + s3 * (v1 * 1 - v2 * ε) < 0 →
      ⟪Δ • cross (w ε) sv, y j - y l⟫ < 0 := by
    intro ε j l a1' a2' a3' b1' b2' b3' sv hs hv neg
    have e1 : det3 (w ε) sv (y j - y l) = det3 sv (y j - y l) (w ε) := by simp [det3]; ring
    rw [real_inner_smul_left, inner_cross_eq_det3, e1, hs, hv, hw]
    simp only
    rw [det3_comb, ← hΔ]
    have := mul_neg_of_neg_of_pos neg Δ2
    linear_combination this
  have perp : ∀ (ε : ℝ) (sv : ℝ³), ⟪Δ • cross (w ε) sv, w ε⟫ = 0 ∧ ⟪Δ • cross (w ε) sv, sv⟫ = 0 := by
    intro ε sv
    simp only [real_inner_smul_left, inner_cross_eq_det3, (det3_rep _ _).1, (det3_rep _ _).2, mul_zero, and_self]
  -- the turns
  have turn : ∀ (a1' a2' a3' b1' b2' b3' c1 c2 c3 : ℝ) (s t' z : ℝ³), s = a1' • p + a2' • e + a3' • g → t' = b1' • p + b2' • e + b3' • g →
      z = c1 • p + c2 • e + c3 • g →
      det3 s t' z = (a1' * (b2' * c3 - b3' * c2) - a2' * (b1' * c3 - b3' * c1) + a3' * (b1' * c2 - b2' * c1)) * Δ := by
    intro a1' a2' a3' b1' b2' b3' c1 c2 c3 s t' z h1 h2 h3
    rw [h1, h2, h3, det3_comb]
  have prod : ∀ P Q : ℝ, 0 ≤ P * Q → 0 ≤ P * Δ * (Q * Δ) := fun P Q h => by
    have := mul_nonneg h Δ2.le
    linear_combination this
  have ai : 0 < a⁻¹ := inv_pos.2 a0
  have ma : m / a = m * a⁻¹ := div_eq_mul_inv _ _
  have aa : a * a⁻¹ = 1 := mul_inv_cancel₀ a0.ne'
  have K00 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1) * (((c) - (1)) * ε - ((k) - (0)) * 1) - (-1) * (((1 - c) - (0)) * ε - ((k) - (0)) * ε) + (0) * (((1 - c) - (0)) * 1 - ((c) - (1)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linarith only [k0]
  have K01 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1) * (((-d) - (1)) * ε - ((f) - (0)) * 1) - (-1) * (((i) - (0)) * ε - ((f) - (0)) * ε) + (0) * (((i) - (0)) * 1 - ((-d) - (1)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linarith only [f0]
  have K02 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1) * (((-a⁻¹) - (1)) * ε - ((m / a) - (0)) * 1) - (-1) * (((a⁻¹) - (0)) * ε - ((m / a) - (0)) * ε) + (0) * (((a⁻¹) - (0)) * 1 - ((-a⁻¹) - (1)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linarith only [mul_pos m0 ai]
  have K03 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1) * (((0) - (1)) * ε - ((0) - (0)) * 1) - (-1) * (((0) - (0)) * ε - ((0) - (0)) * ε) + (0) * (((0) - (0)) * 1 - ((0) - (1)) * ε) < 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    linear_combination hε
  have K06 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1) * (((0) - (1)) * ε - ((1) - (0)) * 1) - (-1) * (((0) - (0)) * ε - ((1) - (0)) * ε) + (0) * (((0) - (0)) * 1 - ((0) - (1)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    norm_num
  have K10 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (i - 1) * (((c) - (0)) * ε - ((k) - (0)) * 1) - (-d) * (((1 - c) - (1)) * ε - ((k) - (0)) * ε) + (f) * (((1 - c) - (1)) * 1 - ((c) - (0)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linear_combination AB
  have K12 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (i - 1) * (((-a⁻¹) - (0)) * ε - ((m / a) - (0)) * 1) - (-d) * (((a⁻¹) - (1)) * ε - ((m / a) - (0)) * ε) + (f) * (((a⁻¹) - (1)) * 1 - ((-a⁻¹) - (0)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linear_combination mul_neg_of_neg_of_pos (sub_neg.2 u) ai + f * aa
  have K13 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (i - 1) * (((0) - (0)) * ε - ((0) - (0)) * 1) - (-d) * (((0) - (1)) * ε - ((0) - (0)) * ε) + (f) * (((0) - (1)) * 1 - ((0) - (0)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linarith only [f0]
  have K14 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (i - 1) * (((1) - (0)) * ε - ((0) - (0)) * 1) - (-d) * (((0) - (1)) * ε - ((0) - (0)) * ε) + (f) * (((0) - (1)) * 1 - ((1) - (0)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linarith only [f0]
  have K16 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (i - 1) * (((0) - (0)) * ε - ((1) - (0)) * 1) - (-d) * (((0) - (1)) * ε - ((1) - (0)) * ε) + (f) * (((0) - (1)) * 1 - ((0) - (0)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linear_combination sf
  have K20 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (-i) * (((c) - (-d)) * ε - ((k) - (f)) * 1) - (d) * (((1 - c) - (i)) * ε - ((k) - (f)) * ε) + (1 - f) * (((1 - c) - (i)) * 1 - ((c) - (-d)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linear_combination AQ
  have K22 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (-i) * (((-a⁻¹) - (-d)) * ε - ((m / a) - (f)) * 1) - (d) * (((a⁻¹) - (i)) * ε - ((m / a) - (f)) * ε) + (1 - f) * (((a⁻¹) - (i)) * 1 - ((-a⁻¹) - (-d)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linear_combination mul_neg_of_neg_of_pos (sub_neg.2 v) ai + i * aa
  have K23 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (-i) * (((0) - (-d)) * ε - ((0) - (f)) * 1) - (d) * (((0) - (i)) * ε - ((0) - (f)) * ε) + (1 - f) * (((0) - (i)) * 1 - ((0) - (-d)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linarith only [i0]
  have K24 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (-i) * (((1) - (-d)) * ε - ((0) - (f)) * 1) - (d) * (((0) - (i)) * ε - ((0) - (f)) * ε) + (1 - f) * (((0) - (i)) * 1 - ((1) - (-d)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linarith only [i0]
  have K25 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (-i) * (((0) - (-d)) * ε - ((0) - (f)) * 1) - (d) * (((1) - (i)) * ε - ((0) - (f)) * ε) + (1 - f) * (((1) - (i)) * 1 - ((0) - (-d)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linear_combination sf
  have K30 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0) * (((c) - (0)) * ε - ((k) - (1)) * 1) - (1) * (((1 - c) - (0)) * ε - ((k) - (1)) * ε) + (-1) * (((1 - c) - (0)) * 1 - ((c) - (0)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linarith only [c1']
  have K31 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0) * (((-d) - (0)) * ε - ((f) - (1)) * 1) - (1) * (((i) - (0)) * ε - ((f) - (1)) * ε) + (-1) * (((i) - (0)) * 1 - ((-d) - (0)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linarith only [i0]
  have K32 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0) * (((-a⁻¹) - (0)) * ε - ((m / a) - (1)) * 1) - (1) * (((a⁻¹) - (0)) * ε - ((m / a) - (1)) * ε) + (-1) * (((a⁻¹) - (0)) * 1 - ((-a⁻¹) - (0)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    linarith only [ai]
  have K33 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0) * (((0) - (0)) * ε - ((0) - (1)) * 1) - (1) * (((0) - (0)) * ε - ((0) - (1)) * ε) + (-1) * (((0) - (0)) * 1 - ((0) - (0)) * ε) < 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    linear_combination hε
  have K35 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0) * (((0) - (0)) * ε - ((0) - (1)) * 1) - (1) * (((1) - (0)) * ε - ((0) - (1)) * ε) + (-1) * (((1) - (0)) * 1 - ((0) - (0)) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul, ma]
    norm_num
  have T1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (i - 1) * ((d) * ε - (1 - f) * 1) - (-d) * ((-i) * ε - (1 - f) * ε) + (f) * ((-i) * 1 - (d) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul]
    linear_combination sf
  have T2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (-i) * ((1) * ε - (-1) * 1) - (d) * ((0) * ε - (-1) * ε) + (1 - f) * ((0) * 1 - (1) * ε) < 0 := by
    refine ev_neg (by fun_prop) ?_
    simp only [mul_zero, zero_mul]
    linear_combination i0
  have mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ), w ε ∈ {u | HasOutline y u r ∧ ∀ i, 0 ≤ det3 (y (r (i + 1)) - y (r i)) (y (r (i + 2)) - y (r (i + 1))) u *
      det3 (y (r (i + 1)) - y (r i)) (y (r (i + 2)) - y (r (i + 1))) (p - e)} := by
    filter_upwards [K00.and (K01.and (K02.and (K03.and (K06.and (K10.and (K12.and (K13.and (K14.and (K16.and (K20.and (K22.and (K23.and (K24.and (K25.and (K30.and (K31.and (K32.and (K33.and (K35.and (T1.and T2))))))))))))))))))))] with ε h
    obtain ⟨qK00, qK01, qK02, qK03, qK06, qK10, qK12, qK13, qK14, qK16, qK20, qK22, qK23, qK24, qK25, qK30, qK31, qK32, qK33, qK35, qT1, qT2⟩ := h
    refine ⟨⟨fun h => hdet ?_, fun i => ?_⟩, fun i => ?_⟩
    · have e1 : det3 p (w ε) g = det3 p e g := by simp [hw, det3]; ring
      have e2 : det3 p (w ε) g = 0 := by rw [h]; simp [det3]
      linarith only [e1, e2, hΔ]
    · fin_cases i
      · change ∃ μ : ℝ³, ⟪μ, w ε⟫ = 0 ∧ ⟪μ, y 5 - y 4⟫ = 0 ∧ ∀ j, j ≠ 4 → j ≠ 5 → ⟪μ, y j - y 4⟫ < 0
        refine ⟨Δ • cross (w ε) (y 5 - y 4), (perp _ _).1, (perp _ _).2, fun j n1 n2 => ?_⟩
        fin_cases j
        · exact side ε 0 4 _ _ _ _ _ _ _ s0 (diff _ _ _ _ _ _ _ _ h0 h4) qK00
        · exact side ε 1 4 _ _ _ _ _ _ _ s0 (diff _ _ _ _ _ _ _ _ h1 h4) qK01
        · exact side ε 2 4 _ _ _ _ _ _ _ s0 (diff _ _ _ _ _ _ _ _ h2 h4) qK02
        · exact side ε 3 4 _ _ _ _ _ _ _ s0 (diff _ _ _ _ _ _ _ _ h3 h4) qK03
        · exact absurd rfl n1
        · exact absurd rfl n2
        · exact side ε 6 4 _ _ _ _ _ _ _ s0 (diff _ _ _ _ _ _ _ _ h6 h4) qK06
      · change ∃ μ : ℝ³, ⟪μ, w ε⟫ = 0 ∧ ⟪μ, y 1 - y 5⟫ = 0 ∧ ∀ j, j ≠ 5 → j ≠ 1 → ⟪μ, y j - y 5⟫ < 0
        refine ⟨Δ • cross (w ε) (y 1 - y 5), (perp _ _).1, (perp _ _).2, fun j n1 n2 => ?_⟩
        fin_cases j
        · exact side ε 0 5 _ _ _ _ _ _ _ s1 (diff _ _ _ _ _ _ _ _ h0 h5) qK10
        · exact absurd rfl n2
        · exact side ε 2 5 _ _ _ _ _ _ _ s1 (diff _ _ _ _ _ _ _ _ h2 h5) qK12
        · exact side ε 3 5 _ _ _ _ _ _ _ s1 (diff _ _ _ _ _ _ _ _ h3 h5) qK13
        · exact side ε 4 5 _ _ _ _ _ _ _ s1 (diff _ _ _ _ _ _ _ _ h4 h5) qK14
        · exact absurd rfl n1
        · exact side ε 6 5 _ _ _ _ _ _ _ s1 (diff _ _ _ _ _ _ _ _ h6 h5) qK16
      · change ∃ μ : ℝ³, ⟪μ, w ε⟫ = 0 ∧ ⟪μ, y 6 - y 1⟫ = 0 ∧ ∀ j, j ≠ 1 → j ≠ 6 → ⟪μ, y j - y 1⟫ < 0
        refine ⟨Δ • cross (w ε) (y 6 - y 1), (perp _ _).1, (perp _ _).2, fun j n1 n2 => ?_⟩
        fin_cases j
        · exact side ε 0 1 _ _ _ _ _ _ _ s2 (diff _ _ _ _ _ _ _ _ h0 h1) qK20
        · exact absurd rfl n1
        · exact side ε 2 1 _ _ _ _ _ _ _ s2 (diff _ _ _ _ _ _ _ _ h2 h1) qK22
        · exact side ε 3 1 _ _ _ _ _ _ _ s2 (diff _ _ _ _ _ _ _ _ h3 h1) qK23
        · exact side ε 4 1 _ _ _ _ _ _ _ s2 (diff _ _ _ _ _ _ _ _ h4 h1) qK24
        · exact side ε 5 1 _ _ _ _ _ _ _ s2 (diff _ _ _ _ _ _ _ _ h5 h1) qK25
        · exact absurd rfl n2
      · change ∃ μ : ℝ³, ⟪μ, w ε⟫ = 0 ∧ ⟪μ, y 4 - y 6⟫ = 0 ∧ ∀ j, j ≠ 6 → j ≠ 4 → ⟪μ, y j - y 6⟫ < 0
        refine ⟨Δ • cross (w ε) (y 4 - y 6), (perp _ _).1, (perp _ _).2, fun j n1 n2 => ?_⟩
        fin_cases j
        · exact side ε 0 6 _ _ _ _ _ _ _ s3 (diff _ _ _ _ _ _ _ _ h0 h6) qK30
        · exact side ε 1 6 _ _ _ _ _ _ _ s3 (diff _ _ _ _ _ _ _ _ h1 h6) qK31
        · exact side ε 2 6 _ _ _ _ _ _ _ s3 (diff _ _ _ _ _ _ _ _ h2 h6) qK32
        · exact side ε 3 6 _ _ _ _ _ _ _ s3 (diff _ _ _ _ _ _ _ _ h3 h6) qK33
        · exact absurd rfl n2
        · exact side ε 5 6 _ _ _ _ _ _ _ s3 (diff _ _ _ _ _ _ _ _ h5 h6) qK35
        · exact absurd rfl n1
    · fin_cases i
      · change 0 ≤ det3 (y 5 - y 4) (y 1 - y 5) (w ε) * det3 (y 5 - y 4) (y 1 - y 5) (p - e)
        rw [turn _ _ _ _ _ _ _ _ _ _ _ _ s0 s1 rfl, turn _ _ _ _ _ _ _ _ _ _ _ _ s0 s1 et]
        refine prod _ _ ?_
        refine le_of_eq ?_
        ring
      · change 0 ≤ det3 (y 1 - y 5) (y 6 - y 1) (w ε) * det3 (y 1 - y 5) (y 6 - y 1) (p - e)
        rw [turn _ _ _ _ _ _ _ _ _ _ _ _ s1 s2 rfl, turn _ _ _ _ _ _ _ _ _ _ _ _ s1 s2 et]
        refine prod _ _ ?_
        exact mul_nonneg_of_nonpos_of_nonpos qT1.le (by linarith only [e'])
      · change 0 ≤ det3 (y 6 - y 1) (y 4 - y 6) (w ε) * det3 (y 6 - y 1) (y 4 - y 6) (p - e)
        rw [turn _ _ _ _ _ _ _ _ _ _ _ _ s2 s3 rfl, turn _ _ _ _ _ _ _ _ _ _ _ _ s2 s3 et]
        refine prod _ _ ?_
        exact mul_nonneg_of_nonpos_of_nonpos qT2.le (by linarith only [e'])
      · change 0 ≤ det3 (y 4 - y 6) (y 5 - y 4) (w ε) * det3 (y 4 - y 6) (y 5 - y 4) (p - e)
        rw [turn _ _ _ _ _ _ _ _ _ _ _ _ s3 s0 rfl, turn _ _ _ _ _ _ _ _ _ _ _ _ s3 s0 et]
        refine prod _ _ ?_
        refine le_of_eq ?_
        ring
  have lim : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 e) := by
    have h : Continuous w := by rw [hw]; fun_prop
    have t := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have w0 : w 0 = e := by simp [hw]
    rwa [w0] at t
  exact H e (mem_closure_of_tendsto lim mem)

/-! ### The solid -/

private theorem convexIndependent_of (R : N.Ring x U V) : ConvexIndependent ℝ ((↑) : (univ.image x) → ℝ³) := by
  have key : ∀ i : Fin 7, ∀ (s t r : Finset (Fin 7)) (n m l : ℝ³), IsOuterNormal x s n → IsOuterNormal x t m → IsOuterNormal x r l →
      i ∈ s → i ∈ t → i ∈ r → (∀ j, j ≠ i → j ∉ s ∨ j ∉ t ∨ j ∉ r) → ∃ w : ℝ³, ∀ j, j ≠ i → ⟪w, x j⟫ < ⟪w, x i⟫ := by
    intro i s t r n m l hn hm hl is it ir out
    refine ⟨n + m + l, fun j hj => ?_⟩
    have le : ∀ {s : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal x s n → i ∈ s → ⟪n, x j⟫ ≤ ⟪n, x i⟫ ∧ (j ∉ s → ⟪n, x j⟫ < ⟪n, x i⟫) := by
      intro s n h hi
      refine ⟨?_, (h i hi j).2⟩
      by_cases hs : j ∈ s
      · exact ((h i hi j).1 hs).le
      · exact ((h i hi j).2 hs).le
    have l1 := le hn is
    have l2 := le hm it
    have l3 := le hl ir
    simp only [inner_add_left]
    rcases out j hj with h | h | h
    · linarith only [l1.2 h, l2.1, l3.1]
    · linarith only [l1.1, l2.2 h, l3.1]
    · linarith only [l1.1, l2.1, l3.2 h]
  have h := MinimalityExtra.OddMove.convexIndependent_of_expose (w := x) fun i => by
    fin_cases i
    · exact key 0 _ _ _ _ _ _ R.a0 R.a4 R.b0 (by decide) (by decide) (by decide) (by decide)
    · exact key 1 _ _ _ _ _ _ R.a1 R.a0 R.b1 (by decide) (by decide) (by decide) (by decide)
    · exact key 2 _ _ _ _ _ _ R.a2 R.a1 R.b2 (by decide) (by decide) (by decide) (by decide)
    · exact key 3 _ _ _ _ _ _ R.a3 R.a2 R.b3 (by decide) (by decide) (by decide) (by decide)
    · exact key 4 _ _ _ _ _ _ R.a4 R.a3 R.b4 (by decide) (by decide) (by decide) (by decide)
    · exact key 5 _ _ _ _ _ _ R.a0 R.a2 R.a4 (by decide) (by decide) (by decide) (by decide)
    · exact key 6 _ _ _ _ _ _ R.b0 R.b2 R.b4 (by decide) (by decide) (by decide) (by decide)
  have h' := h.range
  rwa [show Set.range x = ((univ.image x : Finset ℝ³) : Set ℝ³) by simp] at h'

/-- `b = 1`, `J + c = 1`, `J + k < 1`, `i + f < 1 + d` and `u < 0`: the solid itself is locally Rupert. -/
private theorem core (R : N.Ring x U V) (L : N.Label) (b1 : N.b = 1) (Jc : N.J + N.c = 1) (Jm : N.J * N.m < N.k) (am : N.m < N.a) (a1 : 1 < N.a)
    (Jk : N.J + N.k < 1) (e' : N.i + N.f < 1 + N.d) (u : (1 - N.i) * N.m < N.f * (N.a - 1)) : IsLocallyRupert (univ.image x) := by
  have hci := convexIndependent_of R
  have hdet := TwoSeenApexFaces.det_ne R
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have i1 : N.i < 1 := L.iJ.trans L.J1
  have c1 : N.c < 1 := by linarith
  have k1 : N.k < 1 := by linarith
  have id0 : 0 < N.i - N.d := by
    have := L.di
    rw [b1, mul_one] at this
    linarith
  have id1 : N.i - N.d < 1 := by linarith [L.d0]
  have inside : N.f < 1 - (1 - N.k) * (N.i - N.d) := by
    have := mul_pos L.k0 id0
    linarith
  have hJ : N.J = 1 - N.c := by linarith
  have C : Coords x (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) N.a N.m N.i N.d N.f N.c N.k := by
    refine ⟨rfl, rfl, rfl, by rw [R.hA, hJ], R.hB, ?_⟩
    have h := R.hm
    rw [b1, one_smul] at h
    rw [h, div_eq_inv_mul]
    have a0 : N.a ≠ 0 := by linarith
    match_scalars <;> field_simp <;> ring
  have T : x 5 - x 3 - (x 4 - x 3) ≠ 0 := fun h => hdet (by rw [sub_eq_zero.1 h]; simp [det3]; ring)
  have ck : N.k < N.c := by linarith
  -- the row, and the three kinds of views
  by_contra nr
  have sf : 1 < N.i + N.f := by
    have es := L.es
    have R1 := L.R1
    have h1 : (1 - N.J) = N.c := by linarith
    rw [h1] at es R1
    have h2 : N.c * N.f = N.s1 * N.c * (1 - N.i + N.d) + (1 - N.i) * N.k := by
      linear_combination -es
    have h3 : (N.c - N.k) * (1 - N.i + N.d) < N.s1 * N.c * (1 - N.i + N.d) :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith [L.d0])
    have h4 := mul_nonneg L.d0.le (sub_pos.2 ck).le
    have h5 : N.c * (1 - N.i) < N.c * N.f := by linarith
    linarith [lt_of_mul_lt_mul_left h5 L.c0.le]
  have AB : (1 - N.i) * N.k < N.c * N.f := by
    have h : 0 < N.s1 * (N.c * (1 - N.i) + N.d * (1 - N.J)) :=
      mul_pos L.s10 (add_pos (mul_pos L.c0 (sub_pos.2 i1)) (mul_pos L.d0 (sub_pos.2 L.J1)))
    have es := L.es
    rw [show 1 - N.J = N.c by linarith] at es h
    linarith
  have AQ : (1 - N.f) * (1 - N.c) < N.i * (1 - N.k) := by
    have e : N.i * (1 - N.k) - (1 - N.f) * N.J = N.s0 * (N.i * N.c + N.J * N.d) := by linear_combination N.J * L.e2 - N.i * L.e1
    have : 0 < N.s0 * (N.i * N.c + N.J * N.d) := mul_pos (L.s10.trans L.s01) (add_pos (mul_pos L.i0 L.c0) (mul_pos J0 L.d0))
    rw [← hJ]; linarith
  have v : 1 - N.f < N.i * (N.a - N.m) := v_neg R L b1 Jc Jm a1 u (by linarith [L.d0])
  have RW := row C hdet nr a1 L.m0 L.c0 L.k0 L.i0 L.f0 sf e' AB u AQ v c1
  obtain ⟨t, ht⟩ : ∃ t, t = x 5 - x 3 - (x 4 - x 3) := ⟨_, rfl⟩
  have pt : x 5 - x 3 = t + (x 4 - x 3) := by rw [ht]; abel
  rw [← ht] at RW T
  have TT : 0 < ⟪t, t⟫ := real_inner_self_pos.2 T
  obtain ⟨G, hG⟩ : ∃ G, G = ⟪t, x 6 - x 3⟫ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ⟪t, (x 4 - x 3) + (1 - N.c) • t⟫ := ⟨_, rfl⟩
  have eX : ⟪t, x 4 - x 3⟫ = X - N.J * ⟪t, t⟫ := by rw [hX, inner_add_right, real_inner_smul_right, hJ]; ring
  have eP : ⟪t, x 5 - x 3⟫ = X + (1 - N.J) * ⟪t, t⟫ := by rw [pt, inner_add_right, eX]; ring
  have JT := mul_pos J0 TT
  have JT' := mul_pos (sub_pos.2 L.J1) TT
  have quad : ∀ σ s : ℝ, s = 1 ∨ s = -1 → 0 < σ * (X - (1 - N.k) * G) → (s = 1 → 0 < σ * (X + (1 - N.J) * ⟪t, t⟫)) →
      (s = -1 → 0 < σ * (X - N.J * ⟪t, t⟫)) → False := by
    intro σ s hs r lP lE
    rw [← eP] at lP
    rw [← eX] at lE
    rw [hX, hG, ht] at r
    rw [ht] at lP lE
    exact nr (quad_case C hdet hci a1 L.m0 am L.c0 c1 L.k0 id0 id1 L.f0 inside hs r lP lE)
  have chords : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → 0 < σ * G → σ * X < σ * G → -(N.k * (σ * G)) < σ * X → False := by
    intro σ hσ h1 h2 h3
    rw [hG, ht] at h1
    rw [hX, hG, ht] at h2 h3
    exact nr (chords_case C hdet a1 L.m0 am L.c0 c1 L.k0 id0 id1 L.f0 inside hσ h1 h2 h3)
  have kG : ∀ {G : ℝ}, 0 < G → 0 < N.k * G ∧ 0 < (1 - N.k) * G := fun h => ⟨mul_pos L.k0 h, mul_pos (sub_pos.2 k1) h⟩
  rcases lt_trichotomy G 0 with g | g | g
  · have h := kG (neg_pos.2 g)
    rcases le_or_gt X G with l | l
    · exact quad (-1) (-1) (.inr rfl) (by linarith) (fun c => by norm_num at c) (fun _ => by linarith)
    rcases le_or_gt (-(N.k * G)) X with r | r
    · exact quad 1 1 (.inl rfl) (by linarith) (fun _ => by linarith) (fun c => by norm_num at c)
    exact chords (-1) (.inr rfl) (by linarith) (by linarith) (by linarith)
  · rcases lt_trichotomy X 0 with l | l | l
    · exact quad (-1) (-1) (.inr rfl) (by rw [g]; linarith) (fun c => by norm_num at c) (fun _ => by linarith)
    · -- level
      linarith only [RW, eX, l, JT, real_inner_comm t (x 4 - x 3)]
    · exact quad 1 1 (.inl rfl) (by rw [g]; linarith) (fun _ => by linarith) (fun c => by norm_num at c)
  · have h := kG g
    rcases le_or_gt G X with l | l
    · exact quad 1 1 (.inl rfl) (by linarith) (fun _ => by linarith) (fun c => by norm_num at c)
    rcases le_or_gt X (-(N.k * G)) with r | r
    · exact quad (-1) (-1) (.inr rfl) (by linarith) (fun c => by norm_num at c) (fun _ => by linarith)
    exact chords 1 (.inl rfl) (by linarith) (by linarith) (by linarith)

/-- The solid with the vertices in the numbering `1 0 4 3 2`, for `J + k ≥ 1` and `m > a - 1`: two parallel faces. -/
private theorem parallel (R : N.Ring x U V) (L : N.Label) (b1 : N.b = 1) (Jc : N.J + N.c = 1) (Jm : N.J * N.m < N.k) (am : N.m < N.a)
    (e' : N.i + N.f ≤ 1 + N.d) (Jk : 1 ≤ N.J + N.k) (wide : N.a - 1 < N.m) : Loc x := by
  intro A
  set σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 5, 6] with hσ
  have inj : Function.Injective σ := by rw [hσ]; decide
  have nc : ∀ {s t : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal x s n → t.image σ = s → IsOuterNormal (fun j => x (σ j)) t n :=
    fun h e => LoneHiddenFace.normal_comp inj h e
  have a0 : 0 < N.a := by linarith [L.a0]
  have c1 : N.c < 1 := by linarith [L.i0.trans L.iJ]
  have id0 : 0 < N.i - N.d := by
    have := L.di
    rw [b1, mul_one] at this
    linarith
  have A3 : N.c * (N.a - N.m) < N.k := by
    have h1 : N.c * (N.a - N.m) < N.c * 1 := mul_lt_mul_of_pos_left (by linarith) L.c0
    linarith
  have hJ : N.J = 1 - N.c := by linarith
  have hm := R.hm
  rw [b1, one_smul] at hm
  have h2 : x 4 - x 3 = (x 5 - x 3) - N.a • (x 2 - x 3) + N.m • (x 6 - x 3) := by rw [hm]; module
  have h0 : x 0 - x 3 = (x 5 - x 3) - (N.a * N.c) • (x 2 - x 3) + (N.k + N.c * N.m) • (x 6 - x 3) := by
    rw [R.hA, h2, hJ]; module
  have h1 : x 1 - x 3 = (N.i - N.d) • (x 5 - x 3) + (N.d * N.a) • (x 2 - x 3) + (N.f - N.d * N.m) • (x 6 - x 3) := by
    rw [R.hB, h2]; module
  have fdm : 0 < N.f - N.d * N.m := by
    have := L.L0
    rw [b1, one_mul] at this
    linarith
  have key := bipyramidWithParallelFacesIsLocallyRupert (fun j => x (σ j)) ![U 0, U 4, U 3, U 2, U 1] ![V 0, V 4, V 3, V 2, V 1]
    (N.i - N.d) (N.d * N.a) (N.f - N.d * N.m) (N.a * N.c) (N.k + N.c * N.m) N.a N.m
    (nc R.a0 (by rw [hσ]; decide)) (nc R.a4 (by rw [hσ]; decide)) (nc R.a3 (by rw [hσ]; decide)) (nc R.a2 (by rw [hσ]; decide))
    (nc R.a1 (by rw [hσ]; decide)) (nc R.b0 (by rw [hσ]; decide)) (nc R.b4 (by rw [hσ]; decide)) (nc R.b3 (by rw [hσ]; decide))
    (nc R.b2 (by rw [hσ]; decide)) (nc R.b1 (by rw [hσ]; decide))
    h1 h0 h2 (mul_pos L.d0 a0) (mul_pos a0 L.c0) (mul_lt_of_lt_one_right a0 c1) (by
      have : N.c * N.m + N.c * (N.a - N.m) = N.a * N.c := by ring
      linarith) am (by
      have : N.m - N.c * N.m = N.J * N.m := by rw [hJ]; ring
      linarith) (by
      have h1 := mul_pos id0 (add_pos L.k0 (mul_pos L.c0 L.m0))
      have h2 := mul_pos L.d0 L.m0
      linarith) A
  have e : (univ.image fun i => A (x (σ i))) = univ.image fun i => A (x i) := by
    have s : univ.image σ = univ := by rw [hσ]; decide
    conv_rhs => rw [← s, image_image]
    rfl
  rwa [e] at key

theorem tie (R : N.Ring x U V) (L : N.Label) (b1 : N.b = 1) (Jc : N.J + N.c = 1) (K : 0 < N.K) (Jm : N.J * N.m < N.k) : Loc x := by
  by_contra hx
  have F := LoneHiddenFace.facts R L hx K (by
    rw [b1, show 1 - N.J - N.c = 0 by linarith]; simp)
  have a1 := F.a1
  have am : N.m < N.a := by linarith [F.mb]
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have K' : 0 < 1 - N.i - N.d * (N.a - 1) := by
    have h : 0 < N.b * (1 - N.i) - N.d * (N.a - 1) := K
    rwa [b1, one_mul] at h
  rcases le_or_gt (N.f * (N.a - 1)) ((1 - N.i) * N.m) with u | u
  · exact hx (TwoSeenApexFaces.of_parallel R L b1 Jc am Jm u)
  rcases le_or_gt (1 - N.i + N.d) N.f with l | e'
  · exact hx (TwoSeenApexFaces.of_ringEdge R L l u (v_neg R L b1 Jc Jm a1 u (by linarith [L.d0])))
  rcases le_or_gt 1 (N.J + N.k) with Jk | Jk
  · rcases le_or_gt N.m (N.a - 1) with ta | wide
    · refine hx (bipyramidWithTwoViewsOnALineIsLocallyRupert_of_nonneg x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k
        R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 ?_ Jk ta (by linarith) (le_of_lt K))
      have h : 0 < N.s1 * (N.c * (1 - N.i) + N.d * (1 - N.J)) :=
        mul_pos L.s10 (add_pos (mul_pos L.c0 (by linarith [L.iJ, L.J1])) (mul_pos L.d0 (sub_pos.2 L.J1)))
      linarith [L.es]
    · exact hx (parallel R L b1 Jc Jm am (by linarith) Jk wide)
  refine hx fun A => ?_
  exact core (R.map A) L b1 Jc Jm am a1 Jk (by linarith) u

end TieOneHidden

end MinimalityExtra.PentagonalBipyramid
