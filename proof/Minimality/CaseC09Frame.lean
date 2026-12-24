module

public import Minimality.TripleTieObtuse
public import Minimality.SevenTypes
public import Minimality.TriBridge
public import Minimality.CaseC09Alg

@[expose] public section

namespace Minimality.CaseC09

open Finset
open scoped RealInnerProductSpace

/-- What `TriGenPar` and `¬TriGenTieO` give. -/
theorem not_tieO_data {V Q1 Q2 : Finset ℝ³} {v : ℝ³}
    (hP : TriGenPar V Q1 Q2 v) (hT : ¬ TriGenTieO V Q1 Q2 v) :
    ∃ f1 f2 : ℝ³ →ᵃ[ℝ] ℝ, (∀ p ∈ Q1, f1 p = 0) ∧ (∀ p ∈ V, p ∉ Q1 → f1 p < 0) ∧
      (∀ p ∈ Q2, f2 p = 0) ∧ (∀ p ∈ V, p ∉ Q2 → f2 p < 0) ∧
      ∃ e : ℝ³, e ≠ 0 ∧ f1 (v + e) = 0 ∧ f2 (v + e) = 0 ∧
        (∀ p ∈ V, ∀ q ∈ V, p ≠ q → ∀ c : ℝ, q - p = c • e →
          MidPair Q1 Q2 (fun p => ∀ p' ∈ Q1, f2 p ≤ f2 p') (fun q => ∀ q' ∈ Q2, f1 q ≤ f1 q')
            p q) ∧
        ∃ p ∈ Q1, ∃ q ∈ Q2, p ≠ q ∧ (∀ p' ∈ Q1, f2 p ≤ f2 p') ∧ (∀ q' ∈ Q2, f1 q ≤ f1 q') ∧
          ⟪p, e⟫ = ⟪q, e⟫ ∧ ⟪v, e⟫ = ⟪p, e⟫ ∧ 0 < ⟪p - v, q - v⟫ ∧ ⟪q - p, p - v⟫ ≤ 0 ∧
          ⟪p - q, q - v⟫ ≤ 0 ∧
          ¬ OneSided Q1 v p (fun y => ⟪y, e⟫) ∧ ¬ OneSided Q2 v q (fun y => ⟪y, e⟫) := by
  by_contra hcon
  apply hT
  intro f1 f2 z1 n1 z2 n2 e he e1 e2
  refine ⟨hP f1 f2 z1 n1 z2 n2 e he e1 e2, fun p hp q hq hpq h1 h2 => ?_⟩
  by_contra hn
  rw [not_or] at hn
  obtain ⟨hTie, hobt⟩ := hn
  apply hcon
  refine ⟨f1, f2, z1, n1, z2, n2, e, he, e1, e2, hP f1 f2 z1 n1 z2 n2 e he e1 e2, p, hp, q, hq,
    hpq, h1, h2, ?_⟩
  unfold TieHT at hTie
  rw [not_or] at hTie
  obtain ⟨hR, hS⟩ := hTie
  unfold TieHR at hR
  rw [not_or] at hR
  obtain ⟨hH, hK⟩ := hR
  have hpq' : ⟪p, e⟫ = ⟪q, e⟫ := by
    by_contra h
    exact hH (Or.inl h)
  have hvp : ⟪v, e⟫ = ⟪p, e⟫ := by
    by_contra h
    exact hK ⟨hpq', h⟩
  have hS' : ¬ (OneSided Q1 v p (fun y => ⟪y, e⟫) ∨ OneSided Q2 v q (fun y => ⟪y, e⟫) ∨
      0 < ⟪q - p, p - v⟫ ∨ 0 < ⟪p - q, q - v⟫) := fun h => hS ⟨hpq', hvp, h⟩
  simp only [not_or, not_lt] at hS'
  obtain ⟨o1, o2, a1, a2⟩ := hS'
  have hpos : 0 < ⟪p - v, q - v⟫ := by
    by_contra h
    exact hobt ⟨hpq', hvp, not_lt.mp h⟩
  exact ⟨hpq', hvp, hpos, a1, a2, o1, o2⟩

/-! ### The frame: coordinates along `p - v`, `q - v`, `e` -/

theorem frame_indep {f1 f2 : ℝ³ →ᵃ[ℝ] ℝ} {v p q e : ℝ³}
    (he : e ≠ 0) (h1v : f1 v = 0) (h2v : f2 v = 0) (h1p : f1 p = 0) (h2q : f2 q = 0)
    (h1e : f1 (v + e) = 0) (h2e : f2 (v + e) = 0) (h2p : f2 p ≠ 0) (h1q : f1 q ≠ 0)
    (hpe : ⟪p - v, e⟫ = 0) (hqe : ⟪q - v, e⟫ = 0) : LinearIndependent ℝ ![p - v, q - v, e] := by
  have hee : ⟪e, e⟫ ≠ 0 := inner_self_ne_zero.mpr he
  have l1p : f1.linear (p - v) = 0 := by have := aff_sub f1 v p; linarith
  have l1q : f1.linear (q - v) = f1 q := by have := aff_sub f1 v q; linarith
  have l1e : f1.linear e = 0 := by have := aff_add f1 v e; linarith
  have l2p : f2.linear (p - v) = f2 p := by have := aff_sub f2 v p; linarith
  have l2q : f2.linear (q - v) = 0 := by have := aff_sub f2 v q; linarith
  have l2e : f2.linear e = 0 := by have := aff_add f2 v e; linarith
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hg
  have a2 := congrArg f2.linear hg
  have a1 := congrArg f1.linear hg
  have a3 := congrArg (fun y => ⟪y, e⟫) hg
  simp only [map_add, map_smul, l2p, l2q, l2e, smul_eq_mul, map_zero, mul_zero, add_zero] at a2
  simp only [map_add, map_smul, l1p, l1q, l1e, smul_eq_mul, map_zero, mul_zero, zero_add,
    add_zero] at a1
  simp only [inner_add_left, inner_smul_left, hpe, hqe, inner_zero_left, mul_zero, zero_add,
    conj_trivial] at a3
  have g0 : g 0 = 0 := by
    rcases mul_eq_zero.mp a2 with h | h
    · exact h
    · exact absurd h h2p
  have g1 : g 1 = 0 := by
    rcases mul_eq_zero.mp a1 with h | h
    · exact h
    · exact absurd h h1q
  have g2 : g 2 = 0 := by
    rcases mul_eq_zero.mp a3 with h | h
    · exact h
    · exact absurd h hee
  intro i
  fin_cases i <;> assumption

theorem frame_decomp {f1 f2 : ℝ³ →ᵃ[ℝ] ℝ} {v p q e : ℝ³}
    (he : e ≠ 0) (h1v : f1 v = 0) (h2v : f2 v = 0) (h1p : f1 p = 0) (h2q : f2 q = 0)
    (h1e : f1 (v + e) = 0) (h2e : f2 (v + e) = 0) (h2p : f2 p ≠ 0) (h1q : f1 q ≠ 0)
    (hpe : ⟪p - v, e⟫ = 0) (hqe : ⟪q - v, e⟫ = 0) (w : ℝ³) :
    w - v = (f2 w / f2 p) • (p - v) + (f1 w / f1 q) • (q - v) +
      (⟪w - v, e⟫ / ⟪e, e⟫) • e := by
  have hee : ⟪e, e⟫ ≠ 0 := inner_self_ne_zero.mpr he
  have l1p : f1.linear (p - v) = 0 := by have := aff_sub f1 v p; linarith
  have l1q : f1.linear (q - v) = f1 q := by have := aff_sub f1 v q; linarith
  have l1e : f1.linear e = 0 := by have := aff_add f1 v e; linarith
  have l2p : f2.linear (p - v) = f2 p := by have := aff_sub f2 v p; linarith
  have l2q : f2.linear (q - v) = 0 := by have := aff_sub f2 v q; linarith
  have l2e : f2.linear e = 0 := by have := aff_add f2 v e; linarith
  have hli := frame_indep he h1v h2v h1p h2q h1e h2e h2p h1q hpe hqe
  have hspan : Submodule.span ℝ (Set.range ![p - v, q - v, e]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have hw : w - v ∈ Submodule.span ℝ (Set.range ![p - v, q - v, e]) := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc
  have b2 := congrArg f2.linear hc
  have b1 := congrArg f1.linear hc
  have b3 := congrArg (fun y => ⟪y, e⟫) hc
  have e2 : f2.linear (w - v) = f2 w := by have := aff_sub f2 v w; linarith
  have e1 : f1.linear (w - v) = f1 w := by have := aff_sub f1 v w; linarith
  simp only [map_add, map_smul, l2p, l2q, l2e, smul_eq_mul, mul_zero, add_zero, e2] at b2
  simp only [map_add, map_smul, l1p, l1q, l1e, smul_eq_mul, mul_zero, zero_add, add_zero, e1]
    at b1
  simp only [inner_add_left, inner_smul_left, hpe, hqe, mul_zero, zero_add, conj_trivial] at b3
  have c0 : c 0 = f2 w / f2 p := by field_simp; linarith
  have c1 : c 1 = f1 w / f1 q := by field_simp; linarith
  have c2 : c 2 = ⟪w - v, e⟫ / ⟪e, e⟫ := by field_simp; linarith
  rw [← c0, ← c1, ← c2]
  exact hc.symm

/-! ### The sign and range constraints of `Shape09` from the facets (real algebra) -/

section Alg
variable {t u s r h z4 z2 z6 : ℝ}

/-- Facet `012`: the upper middle `m2+` of `F2` is above the plane `z = 0`. -/
lemma z2_pos {a b c : ℝ} (ht : 0 < t) (hs : 0 < s) (hh : 0 < h) (e1 : a * t + c * h = 0)
    (e2 : b * s + c * z2 = 0) (ha : a < 0) (hb : b < 0) : 0 < z2 := by
  have hc : 0 < c := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos ht (neg_pos.2 ha), mul_nonneg (neg_nonneg.2 hc) hh.le]
  by_contra hz
  push Not at hz
  nlinarith [mul_pos hs (neg_pos.2 hb), mul_nonneg hc.le (neg_nonneg.2 hz)]

/-- Facets `3456` and `123`: the lower middle `m1-` of `F1` is below the plane `z = 0`. -/
lemma z4_neg {φ0 a c ψ0 a' c' : ℝ} (hu1 : u < 1) (hh : 0 < h)
    (hφ0 : φ0 < 0) (hψ0 : ψ0 < 0)
    (f3 : φ0 + a = 0) (f4 : φ0 + a * u + c * z4 = 0) (f1 : φ0 + a * t + c * h < 0)
    (g3 : ψ0 + a' = 0) (g1 : ψ0 + a' * t + c' * h = 0) (g4 : ψ0 + a' * u + c' * z4 < 0) :
    z4 < 0 := by
  have ha : a = -φ0 := by linarith
  have ha' : a' = -ψ0 := by linarith
  have E1 : c * z4 = (-φ0) * (1 - u) := by rw [ha] at f4; linarith
  have E2 : c * h < (-φ0) * (1 - t) := by rw [ha] at f1; nlinarith
  have E3 : c' * h = (-ψ0) * (1 - t) := by rw [ha'] at g1; linarith
  have E4 : c' * z4 < (-ψ0) * (1 - u) := by rw [ha'] at g4; nlinarith
  have hM : 0 < -φ0 := neg_pos.2 hφ0
  have hN : 0 < -ψ0 := neg_pos.2 hψ0
  have hz : z4 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at E1
    have : 0 < (-φ0) * (1 - u) := mul_pos hM (by linarith)
    linarith
  by_contra hneg
  push Not at hneg
  have hz4 : 0 < z4 := lt_of_le_of_ne hneg (Ne.symm hz)
  have k1 : (1 - u) * h < (1 - t) * z4 := by
    have : (-φ0) * ((1 - u) * h) < (-φ0) * ((1 - t) * z4) := by
      have := mul_lt_mul_of_pos_right E2 hz4
      nlinarith
    exact lt_of_mul_lt_mul_left this hM.le
  have k2 : (1 - t) * z4 < (1 - u) * h := by
    have : (-ψ0) * ((1 - t) * z4) < (-ψ0) * ((1 - u) * h) := by
      have := mul_lt_mul_of_pos_right E4 hh
      nlinarith
    exact lt_of_mul_lt_mul_left this hN.le
  linarith

/-- Facets `3456` (planarity) and the relation of `z4`, `z6`. -/
lemma z6_rel {φ0 a b c : ℝ} (hu1 : u < 1) (hr1 : r < 1) (hφ0 : φ0 < 0) (hz4 : z4 < 0)
    (f3 : φ0 + a = 0) (f5 : φ0 + b = 0) (f4 : φ0 + a * u + c * z4 = 0)
    (f6 : φ0 + b * r + c * z6 = 0) :
    z6 < 0 ∧ z6 * (1 - u) = (1 - r) * z4 := by
  have ha : a = -φ0 := by linarith
  have hb : b = -φ0 := by linarith
  have E1 : c * z4 = (-φ0) * (1 - u) := by rw [ha] at f4; linarith
  have E2 : c * z6 = (-φ0) * (1 - r) := by rw [hb] at f6; linarith
  have hM : 0 < -φ0 := neg_pos.2 hφ0
  have p1 : 0 < (-φ0) * (1 - u) := mul_pos hM (by linarith)
  have p2 : 0 < (-φ0) * (1 - r) := mul_pos hM (by linarith)
  have hc : c < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hc (neg_nonneg.2 hz4.le)]
  refine ⟨?_, ?_⟩
  · by_contra hz
    push Not at hz
    nlinarith [mul_nonneg (neg_nonneg.2 hc.le) hz]
  · have : (-φ0) * (z6 * (1 - u)) = (-φ0) * ((1 - r) * z4) := by
      have h1 : z6 * (c * z4) = z6 * ((-φ0) * (1 - u)) := by rw [E1]
      have h2 : z4 * (c * z6) = z4 * ((-φ0) * (1 - r)) := by rw [E2]
      nlinarith
    exact mul_left_cancel₀ hM.ne' this

/-- Facet `235`: the roof `b+ < d+` of type 09. -/
lemma roof_of {χ0 a b c : ℝ} (hs1 : s < 1) (ht1 : t < 1) (hh : 0 < h) (hz2 : 0 < z2)
    (hχ0 : χ0 < 0) (f3 : χ0 + a = 0) (f5 : χ0 + b = 0) (f2 : χ0 + b * s + c * z2 = 0)
    (f1 : χ0 + a * t + c * h < 0) : h / (1 - t) < z2 / (1 - s) := by
  have ha : a = -χ0 := by linarith
  have hb : b = -χ0 := by linarith
  have E1 : c * z2 = (-χ0) * (1 - s) := by rw [hb] at f2; linarith
  have E2 : c * h < (-χ0) * (1 - t) := by rw [ha] at f1; nlinarith
  have hN : 0 < -χ0 := neg_pos.2 hχ0
  have key : (1 - s) * h < (1 - t) * z2 := by
    have : (-χ0) * ((1 - s) * h) < (-χ0) * ((1 - t) * z2) := by
      have := mul_lt_mul_of_pos_right E2 hz2
      nlinarith
    exact lt_of_mul_lt_mul_left this hN.le
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

end Alg

/-! ### The frame -/

/-- **The normal-form frame of type 09's case (c)** (FEWER-FACES-PROOFS.md §27, continued (2) §0;
labels `(v, xa, m1+, m1-, xb, m2+, m2-) = (0, 3, 1, 4, 5, 2, 6)`): the basis
`u₁ = x 3 - x 0`, `u₂ = x 5 - x 0`, `e` (the direction of the line of the planes of the faces
`0134`, `0256`) of `ℝ³`, in which the seven points are `x 0 = 0`, `x 3 = (1, 0, 0)`,
`x 5 = (0, 1, 0)`, `x 1 = (t+, 0, h+)`, `x 4 = (t-, 0, -h-)`, `x 2 = (0, s+, k+)`,
`x 6 = (0, s-, -k-)` with `S : Shape09` (the constraints of `Shape09` included, `k-` the
determined one), and the Euclidean metric is the Gram matrix of `(u₁, u₂, e)`:
`G = diag(A, g)`, `A = [[A11, A12], [A12, A22]]` with `0 < A12 ≤ min (A11, A22)`
(`CaseC18.Frame7.inner_frame` for `toFrame7`).  The strict `A12 < A11`, `A12 < A22` (acute far angles) is *not* given by
`¬TriGenTieO`: a right far angle is allowed by `TieHT` (the paper's codimension-3 item). -/
structure Frame09 (x : Fin 7 → ℝ³) where
  e : ℝ³
  S : Shape09
  e_ne : e ≠ 0
  indep : LinearIndependent ℝ ![x 3 - x 0, x 5 - x 0, e]
  x1_eq : x 1 = x 0 + S.tp • (x 3 - x 0) + S.hp • e
  x4_eq : x 4 = x 0 + S.tm • (x 3 - x 0) - S.hm • e
  x2_eq : x 2 = x 0 + S.sp • (x 5 - x 0) + S.kp • e
  x6_eq : x 6 = x 0 + S.sm • (x 5 - x 0) - S.km • e
  inner_u1_e : ⟪x 3 - x 0, e⟫ = 0
  inner_u2_e : ⟪x 5 - x 0, e⟫ = 0
  A12_pos : 0 < ⟪x 3 - x 0, x 5 - x 0⟫
  A12_le_A11 : ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 3 - x 0, x 3 - x 0⟫
  A12_le_A22 : ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 5 - x 0, x 5 - x 0⟫

namespace Frame09

variable {x : Fin 7 → ℝ³} (F : Frame09 x)

end Frame09

theorem eval_dec (φ : ℝ³ →ᵃ[ℝ] ℝ) {v p q w e : ℝ³} {X Y Z : ℝ}
    (hw : w - v = X • (p - v) + Y • (q - v) + Z • e) :
    φ w = φ v + X * (φ p - φ v) + Y * (φ q - φ v) + Z * φ.linear e := by
  have h1 := aff_sub φ v w
  have h2 := aff_sub φ v p
  have h3 := aff_sub φ v q
  rw [hw] at h1
  simp only [map_add, map_smul, smul_eq_mul] at h1
  have e2 : φ.linear (p - v) = φ p - φ v := by linarith
  have e3 : φ.linear (q - v) = φ q - φ v := by linarith
  rw [e2, e3] at h1
  linarith

/-! ### From `TriGenPar ∧ ¬TriGenTieO` to the frame -/

private lemma two_sided_real {Zm Zm' c : ℝ} (h : Zm * c < 0) (h' : Zm' * c < 0)
    (h1 : 0 ≤ Zm ∨ 0 ≤ Zm') (h2 : Zm ≤ 0 ∨ Zm' ≤ 0) : False := by
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have a : 0 < Zm := by
      by_contra ha; push Not at ha; nlinarith [mul_nonneg_of_nonpos_of_nonpos ha hc.le]
    have b : 0 < Zm' := by
      by_contra ha; push Not at ha; nlinarith [mul_nonneg_of_nonpos_of_nonpos ha hc.le]
    rcases h2 with h2 | h2 <;> linarith
  · rw [hc] at h; simp at h
  · have a : Zm < 0 := by
      by_contra ha; push Not at ha; nlinarith [mul_nonneg ha hc.le]
    have b : Zm' < 0 := by
      by_contra ha; push Not at ha; nlinarith [mul_nonneg ha hc.le]
    rcases h1 with h1 | h1 <;> linarith

private theorem two_sided_of_not_oneSided {Q : Finset ℝ³} {v p m m' : ℝ³} {g : ℝ³ → ℝ}
    (hQ : ∀ y ∈ Q, y = v ∨ y = p ∨ y = m ∨ y = m')
    (h : ¬ OneSided Q v p g) : (g v ≤ g m ∨ g v ≤ g m') ∧ (g m ≤ g v ∨ g m' ≤ g v) := by
  constructor
  · by_contra hc
    push Not at hc
    apply h
    refine ⟨1, Or.inl rfl, fun y hy hyv hyp => ?_⟩
    rcases hQ y hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hyv
    · exact absurd rfl hyp
    · simpa using hc.1
    · simpa using hc.2
  · by_contra hc
    push Not at hc
    apply h
    refine ⟨-1, Or.inr rfl, fun y hy hyv hyp => ?_⟩
    rcases hQ y hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hyv
    · exact absurd rfl hyp
    · simp only [neg_mul, one_mul, neg_lt_neg_iff]; exact hc.1
    · simp only [neg_mul, one_mul, neg_lt_neg_iff]; exact hc.2

/-- A far end of `F1` that is not the corner opposite `v` is impossible: the two other points `m`,
`m'` of the face lie on one side of the line `v p` in the plane of `F1` (the facet `φ` through `v`,
`p` is negative at both), and their depths have the same sign, against two-sidedness. -/
theorem q1_side_contra {Q1 : Finset ℝ³} {f1 f2 : ℝ³ →ᵃ[ℝ] ℝ} {v p q e m m' : ℝ³}
    (he : e ≠ 0) (h1v : f1 v = 0) (h2v : f2 v = 0) (h1p : f1 p = 0) (h2q : f2 q = 0)
    (h1e : f1 (v + e) = 0) (h2e : f2 (v + e) = 0) (h2p : f2 p ≠ 0) (h1q : f1 q ≠ 0)
    (hpe : ⟪p - v, e⟫ = 0) (hqe : ⟪q - v, e⟫ = 0)
    (hm1 : f1 m = 0) (hm1' : f1 m' = 0)
    (φ : ℝ³ →ᵃ[ℝ] ℝ) (hφv : φ v = 0) (hφp : φ p = 0) (hφm : φ m < 0) (hφm' : φ m' < 0)
    (hQ : ∀ y ∈ Q1, y = v ∨ y = p ∨ y = m ∨ y = m')
    (hos : ¬ OneSided Q1 v p (fun y => ⟪y, e⟫)) : False := by
  have hee : 0 < ⟪e, e⟫ := real_inner_self_pos.mpr he
  have ev : ∀ w, f1 w = 0 → φ w = (⟪w - v, e⟫ / ⟪e, e⟫) * φ.linear e := by
    intro w hw
    have := eval_dec φ (frame_decomp he h1v h2v h1p h2q h1e h2e h2p h1q hpe hqe w)
    rw [hw, zero_div, zero_mul, add_zero, hφv, hφp] at this
    linarith
  obtain ⟨o1, o2⟩ := two_sided_of_not_oneSided hQ hos
  have key : ∀ w, ⟪v, e⟫ ≤ ⟪w, e⟫ → 0 ≤ ⟪w - v, e⟫ / ⟪e, e⟫ := fun w hw => by
    rw [inner_sub_left]; exact div_nonneg (by linarith) hee.le
  have key' : ∀ w, ⟪w, e⟫ ≤ ⟪v, e⟫ → ⟪w - v, e⟫ / ⟪e, e⟫ ≤ 0 := fun w hw => by
    rw [inner_sub_left]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hee.le
  refine two_sided_real (Zm := ⟪m - v, e⟫ / ⟪e, e⟫) (Zm' := ⟪m' - v, e⟫ / ⟪e, e⟫)
    (c := φ.linear e) (by rw [← ev m hm1]; exact hφm) (by rw [← ev m' hm1']; exact hφm') ?_ ?_
  · rcases o1 with h | h
    · exact Or.inl (key m h)
    · exact Or.inr (key m' h)
  · rcases o2 with h | h
    · exact Or.inl (key' m h)
    · exact Or.inr (key' m' h)

theorem q2_side_contra {Q2 : Finset ℝ³} {f1 f2 : ℝ³ →ᵃ[ℝ] ℝ} {v p q e m m' : ℝ³}
    (he : e ≠ 0) (h1v : f1 v = 0) (h2v : f2 v = 0) (h1p : f1 p = 0) (h2q : f2 q = 0)
    (h1e : f1 (v + e) = 0) (h2e : f2 (v + e) = 0) (h2p : f2 p ≠ 0) (h1q : f1 q ≠ 0)
    (hpe : ⟪p - v, e⟫ = 0) (hqe : ⟪q - v, e⟫ = 0)
    (hm2 : f2 m = 0) (hm2' : f2 m' = 0)
    (φ : ℝ³ →ᵃ[ℝ] ℝ) (hφv : φ v = 0) (hφq : φ q = 0) (hφm : φ m < 0) (hφm' : φ m' < 0)
    (hQ : ∀ y ∈ Q2, y = v ∨ y = q ∨ y = m ∨ y = m')
    (hos : ¬ OneSided Q2 v q (fun y => ⟪y, e⟫)) : False := by
  have hee : 0 < ⟪e, e⟫ := real_inner_self_pos.mpr he
  have ev : ∀ w, f2 w = 0 → φ w = (⟪w - v, e⟫ / ⟪e, e⟫) * φ.linear e := by
    intro w hw
    have := eval_dec φ (frame_decomp he h1v h2v h1p h2q h1e h2e h2p h1q hpe hqe w)
    rw [hw, zero_div, zero_mul, add_zero, hφv, hφq] at this
    linarith
  obtain ⟨o1, o2⟩ := two_sided_of_not_oneSided hQ hos
  have key : ∀ w, ⟪v, e⟫ ≤ ⟪w, e⟫ → 0 ≤ ⟪w - v, e⟫ / ⟪e, e⟫ := fun w hw => by
    rw [inner_sub_left]; exact div_nonneg (by linarith) hee.le
  have key' : ∀ w, ⟪w, e⟫ ≤ ⟪v, e⟫ → ⟪w - v, e⟫ / ⟪e, e⟫ ≤ 0 := fun w hw => by
    rw [inner_sub_left]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hee.le
  refine two_sided_real (Zm := ⟪m - v, e⟫ / ⟪e, e⟫) (Zm' := ⟪m' - v, e⟫ / ⟪e, e⟫)
    (c := φ.linear e) (by rw [← ev m hm2]; exact hφm) (by rw [← ev m' hm2']; exact hφm') ?_ ?_
  · rcases o1 with h | h
    · exact Or.inl (key m h)
    · exact Or.inr (key m' h)
  · rcases o2 with h | h
    · exact Or.inl (key' m h)
    · exact Or.inr (key' m' h)

theorem not_midPair_far1 {Q1 Q2 : Finset ℝ³} {far1 far2 : ℝ³ → Prop} {p q : ℝ³}
    (hp1 : p ∈ Q1) (hp2 : p ∉ Q2) (hfar : far1 p) : ¬ MidPair Q1 Q2 far1 far2 p q := by
  rintro (⟨_, _, hn, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  · exact hn hfar
  · exact hp2 h
  · exact h hp1

theorem not_midPair_far2 {Q1 Q2 : Finset ℝ³} {far1 far2 : ℝ³ → Prop} {p q : ℝ³}
    (hp2 : p ∈ Q2) (hp1 : p ∉ Q1) (hfar : far2 p) : ¬ MidPair Q1 Q2 far1 far2 p q := by
  rintro (⟨h, _⟩ | ⟨_, _, hn, _⟩ | ⟨_, h, _⟩)
  · exact hp1 h
  · exact hn hfar
  · exact h hp2

end Minimality.CaseC09
