module
public import Minimality.SignSAT.CoreK
public import Minimality.Type02X
public import Minimality.Type02SAT.RuleData

@[expose] public section

/-!
# Type 02: the positions that the SAT core leaves out

`RectPos x`: the facet `0235` is a rectangle, the edge `34` is perpendicular to it, and `01`, `56` are parallel to `34`
(as right angles in the planes of `0134` and `3456`).  At these positions no view of the core works; the corner wedge
`Frame7.wedge_rupert` does.  The symmetry `(0 1)(3 4)(5 6)` of the type gives the second family `RectPos (x ∘ sw)`.
`rectClause_iff`, `rectClause'_iff`: the two class clauses of the core say exactly that `x` is in neither family.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.SignSAT Minimality.H16T.SAT
open Minimality.H29.SAT (V)
open Minimality.CaseC18 (Frame7)
attribute [local instance] Minimality.H02.SAT.shape Minimality.H02.SAT.ruleData Minimality.H02.SAT.tieData
namespace Minimality.H02.SAT
variable {x : Fin 7 → ℝ³}

/-- `0235` is a rectangle, `34` is perpendicular to it, `01` and `56` are parallel to `34`. -/
def RectPos (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 0 - x 2, x 2 - x 5⟫ = 0 ∧ ⟪x 0 - x 2, x 0 - x 3⟫ = 0 ∧ ⟪x 2 - x 5, x 3 - x 5⟫ = 0 ∧
    ⟪x 0 - x 3, x 3 - x 4⟫ = 0 ∧ ⟪x 3 - x 4, x 3 - x 5⟫ = 0 ∧ ⟪x 0 - x 1, x 0 - x 3⟫ = 0 ∧ ⟪x 3 - x 5, x 5 - x 6⟫ = 0

/-- The symmetry `(0 1)(3 4)(5 6)` of type 02. -/
def sw : Equiv.Perm (Fin 7) := Equiv.swap 0 1 * Equiv.swap 3 4 * Equiv.swap 5 6

/-- **The rectangle positions have an inward motion**: `x` is the corner wedge of `Frame7.wedge_rupert`. -/
theorem hasInwardMotion_of_rectPos (hx : Function.Injective x) {nB nC nD nF : ℝ³}
    (hB : ∀ i ∈ ({1, 4} : Finset (Fin 7)), ⟪nB, x i - x 0⟫ = 0) (hB3 : ⟪nB, x 3 - x 0⟫ = 0) (hB0 : nB ≠ 0)
    (hC : ∀ i ∈ ({0, 3, 5} : Finset (Fin 7)), ⟪nC, x i - x 2⟫ = 0) (hC0 : nC ≠ 0)
    (hD : ∀ i ∈ ({1, 4, 6} : Finset (Fin 7)), ⟪nD, x i - x 2⟫ = 0) (hD0 : ⟪nD, x 0 - x 2⟫ < 0) (hD5 : ⟪nD, x 5 - x 2⟫ < 0)
    (hF : ∀ i ∈ ({4, 5, 6} : Finset (Fin 7)), ⟪nF, x i - x 3⟫ = 0) (hF0 : nF ≠ 0)
    (h : RectPos x) : HasInwardMotion (univ.image x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have C0 := hC 0 (by decide); have C3' := hC 3 (by decide); have C5 := hC 5 (by decide)
  have B1 := hB 1 (by decide); have B4 := hB 4 (by decide)
  have D1 := hD 1 (by decide); have D4 := hD 4 (by decide); have D6 := hD 6 (by decide)
  have F4 := hF 4 (by decide); have F5 := hF 5 (by decide); have F6 := hF 6 (by decide)
  clear hB hC hD hF
  have nu : x 0 - x 2 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  have nw : x 4 - x 3 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  have ne : x 5 - x 2 ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  -- the seven points from `x 2`, `u`, `w`, `e` and two numbers
  obtain ⟨u, hu⟩ : ∃ u, u = x 0 - x 2 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = x 5 - x 2 := ⟨_, rfl⟩
  rw [← hu] at nu C0 hD0 h1 h2; rw [← hw] at nw F4; rw [← he] at ne C5 hD5
  have e25 : x 2 - x 5 = -e := by rw [he]; abel
  rw [e25, inner_neg_right, neg_eq_zero] at h1
  rw [e25, inner_neg_left, neg_eq_zero] at h3
  have hz : x 3 - x 2 - u - e = 0 := by
    refine eq_zero_of_orth3 nu ne hC0 h1 (by rwa [real_inner_comm]) (by rwa [real_inner_comm]) ?_ ?_ ?_
    · have : x 3 - x 2 - u - e = -(x 0 - x 3) - e := by rw [hu]; abel
      rw [this, inner_sub_left, inner_neg_left, real_inner_comm, h2, real_inner_comm, h1]; simp
    · have : x 3 - x 2 - u - e = (x 3 - x 5) - u := by rw [he]; abel
      rw [this, inner_sub_left, real_inner_comm, h3, h1]; simp
    · rw [real_inner_comm, inner_sub_right, inner_sub_right, C3', C0, C5]; simp
  have x3 : x 3 = x 2 + u + e := by rw [← sub_eq_zero, ← hz]; abel
  have x0 : x 0 = x 2 + u := by rw [hu]; abel
  have x5 : x 5 = x 2 + e := by rw [he]; abel
  have x4 : x 4 = x 2 + u + w + e := by rw [← sub_eq_zero, hw, x3]; abel
  have e03 : x 0 - x 3 = -e := by rw [x0, x3]; abel
  have e35 : x 3 - x 5 = u := by rw [x3, x5]; abel
  have e34 : x 3 - x 4 = -w := by rw [hw]; abel
  rw [e03, e34, inner_neg_neg] at h4
  rw [e35, e34, inner_neg_left, neg_eq_zero, real_inner_comm] at h5
  rw [e03, inner_neg_right, neg_eq_zero, ← neg_sub, inner_neg_left, neg_eq_zero] at h6
  rw [e35, ← neg_sub, inner_neg_right, neg_eq_zero, real_inner_comm] at h7
  have Be : ⟪nB, e⟫ = 0 := by
    have : x 3 - x 0 = e := by rw [x0, x3]; abel
    rwa [this] at hB3
  have Bw : ⟪nB, w⟫ = 0 := by
    have : w = (x 4 - x 0) - (x 3 - x 0) := by rw [hw]; abel
    rw [this, inner_sub_right, B4, hB3, sub_zero]
  have Fu : ⟪nF, u⟫ = 0 := by
    have : u = -(x 5 - x 3) := by rw [← e35]; abel
    rw [this, inner_neg_right, F5, neg_zero]
  have hww : ⟪w, w⟫ ≠ 0 := (real_inner_self_pos.2 nw).ne'
  -- a vector orthogonal to `a` and `n` is a multiple of `w`
  have par : ∀ {a n y : ℝ³}, a ≠ 0 → n ≠ 0 → ⟪a, w⟫ = 0 → ⟪n, a⟫ = 0 → ⟪n, w⟫ = 0 → ⟪y, a⟫ = 0 → ⟪n, y⟫ = 0 →
      ∃ c : ℝ, y = c • w := by
    intro a n y na nn haw hna hnw hya hny
    refine ⟨⟪y, w⟫ / ⟪w, w⟫, sub_eq_zero.1 (eq_zero_of_orth3 na nw nn haw (by rwa [real_inner_comm])
      (by rwa [real_inner_comm]) ?_ ?_ ?_)⟩
    · rw [inner_sub_left, inner_smul_left, hya, real_inner_comm a w, haw]; simp
    · rw [inner_sub_left, inner_smul_left, conj_trivial, div_mul_cancel₀ _ hww, sub_self]
    · rw [real_inner_comm, inner_sub_right, inner_smul_right, hny, hnw]; simp
  obtain ⟨c, hc⟩ := par ne hB0 h4 Be Bw h6 B1
  obtain ⟨c', hc'⟩ := par nu hF0 h5 Fu F4 h7 (by
    have : x 6 - x 5 = (x 6 - x 3) - (x 5 - x 3) := by abel
    rw [this, inner_sub_right, F6, F5, sub_zero])
  have x1 : x 1 = x 2 + u + c • w := by rw [← hc, x0]; abel
  have x6 : x 6 = x 2 + c' • w + e := by rw [← hc', x5]; abel
  have D1' : ⟪nD, u⟫ + c * ⟪nD, w⟫ = 0 := by
    have : x 1 - x 2 = u + c • w := by rw [x1]; abel
    rwa [this, inner_add_right, inner_smul_right] at D1
  have D4' : ⟪nD, u⟫ + ⟪nD, w⟫ + ⟪nD, e⟫ = 0 := by
    have : x 4 - x 2 = u + w + e := by rw [x4]; abel
    rwa [this, inner_add_right, inner_add_right] at D4
  have D6' : c' * ⟪nD, w⟫ + ⟪nD, e⟫ = 0 := by
    have : x 6 - x 2 = c' • w + e := by rw [x6]; abel
    rwa [this, inner_add_right, inner_smul_right] at D6
  have hW : 0 < ⟪nD, w⟫ := by linarith
  have hcc : c' = 1 - c := by
    have : (c + c' - 1) * ⟪nD, w⟫ = 0 := by linear_combination D1' + D6' - D4'
    rcases mul_eq_zero.1 this with h | h <;> linarith
  have c0 : 0 < c := pos_of_mul_pos_left (by linarith : 0 < c * ⟪nD, w⟫) hW.le
  have c1 : 0 < c' := pos_of_mul_pos_left (by linarith : 0 < c' * ⟪nD, w⟫) hW.le
  let G : Frame7 x :=
    { base := x 2, u1 := u, u2 := w, e := e
      indep := by
        refine linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_
        · intro i; fin_cases i <;> simpa using ‹_›
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
            first | assumption | rwa [real_inner_comm]
      inner_u1_e := h1, inner_u2_e := by rwa [real_inner_comm]
      ptC := CaseC18.wpts c
      x_eq := by
        intro j
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, CaseC18.wpts, Matrix.cons_val]
        · rw [x0]; module
        · rw [x1]; module
        · module
        · rw [x3]; module
        · rw [x4]; module
        · rw [x5]; module
        · rw [x6, hcc]; module }
  exact CaseC18.Frame7.wedge_rupert G c c0 (by linarith) h5 rfl

/-- Differences of points of a facet and of a point off it. -/
private theorem fz {m : ℕ} {S : Fin m → Finset (Fin 7)} {y : Fin 7 → ℝ³} (F : S0xFac m S y) (t : Fin m) {a b : Fin 7} (ha : a ∈ S t)
    (hb : b ∈ S t) : ⟪F.N t, y a - y b⟫ = 0 := by rw [F.inner_sub, F.zero t a ha, F.zero t b hb, sub_zero]
private theorem fn {m : ℕ} {S : Fin m → Finset (Fin 7)} {y : Fin 7 → ℝ³} (F : S0xFac m S y) (t : Fin m) {a b : Fin 7} (ha : a ∉ S t)
    (hb : b ∈ S t) : ⟪F.N t, y a - y b⟫ < 0 := by rw [F.inner_sub, F.zero t b hb, sub_zero]; exact F.neg t a ha

/-- The first class clause: one of the seven products of `RectPos` is not zero. -/
noncomputable def rectClause : List LitW :=
  [(true, .base (.tp 1 13)), (true, .base (.tq 1 13)),
    (true, .base (.tp 1 2)), (true, .base (.tq 1 2)),
    (true, .base (.tp 13 16)), (true, .base (.tq 13 16)),
    (true, .base (.tp 2 15)), (true, .base (.tq 2 15)),
    (true, .base (.tp 15 16)), (true, .base (.tq 15 16)),
    (true, .base (.tp 0 2)), (true, .base (.tq 0 2)),
    (true, .base (.tp 16 20)), (true, .base (.tq 16 20))]

/-- The second class clause, the image of `rectClause` under `(0 1)(3 4)(5 6)`. -/
noncomputable def rectClause' : List LitW :=
  [(true, .base (.tp 6 14)), (true, .base (.tq 6 14)),
    (true, .base (.tp 6 8)), (true, .base (.tq 6 8)),
    (true, .base (.tp 14 19)), (true, .base (.tq 14 19)),
    (true, .base (.tp 8 15)), (true, .base (.tq 8 15)),
    (true, .base (.tp 15 19)), (true, .base (.tq 15 19)),
    (true, .base (.tp 0 8)), (true, .base (.tq 0 8)),
    (true, .base (.tp 19 20)), (true, .base (.tq 19 20))]

/-- **`rectClause` fails exactly at the rectangle positions.** -/
theorem rectClause_iff (F : S0xFac Shape.nF fS x) : ¬ HoldsW (rhoW (geoF F)) rectClause ↔ RectPos x := by
  rw [rectClause]
  simp only [holds_ne_iff, holds_nil, vv_geoF F 0 (by decide) (a := 0) (b := 1) rfl rfl,
    vv_geoF F 1 (by decide) (a := 0) (b := 2) rfl rfl,
    vv_geoF F 2 (by decide) (a := 0) (b := 3) rfl rfl,
    vv_geoF F 13 (by decide) (a := 2) (b := 5) rfl rfl,
    vv_geoF F 15 (by decide) (a := 3) (b := 4) rfl rfl,
    vv_geoF F 16 (by decide) (a := 3) (b := 5) rfl rfl,
    vv_geoF F 20 (by decide) (a := 5) (b := 6) rfl rfl,
    or_false, not_or, not_not]
  rfl

/-- **`rectClause'` fails exactly at the image of the rectangle positions.** -/
theorem rectClause'_iff (F : S0xFac Shape.nF fS x) : ¬ HoldsW (rhoW (geoF F)) rectClause' ↔ RectPos (x ∘ sw) := by
  rw [rectClause']
  simp only [holds_ne_iff, holds_nil, vv_geoF F 0 (by decide) (a := 0) (b := 1) rfl rfl,
    vv_geoF F 6 (by decide) (a := 1) (b := 2) rfl rfl,
    vv_geoF F 8 (by decide) (a := 1) (b := 4) rfl rfl,
    vv_geoF F 14 (by decide) (a := 2) (b := 6) rfl rfl,
    vv_geoF F 15 (by decide) (a := 3) (b := 4) rfl rfl,
    vv_geoF F 19 (by decide) (a := 4) (b := 6) rfl rfl,
    vv_geoF F 20 (by decide) (a := 5) (b := 6) rfl rfl,
    or_false, not_or, not_not]
  have n : ∀ i j : Fin 7, x i - x j = -(x j - x i) := fun i j => (neg_sub _ _).symm
  show _ ↔ ⟪x 1 - x 2, x 2 - x 6⟫ = 0 ∧ ⟪x 1 - x 2, x 1 - x 4⟫ = 0 ∧ ⟪x 2 - x 6, x 4 - x 6⟫ = 0 ∧ ⟪x 1 - x 4, x 4 - x 3⟫ = 0 ∧
    ⟪x 4 - x 3, x 4 - x 6⟫ = 0 ∧ ⟪x 1 - x 0, x 1 - x 4⟫ = 0 ∧ ⟪x 4 - x 6, x 6 - x 5⟫ = 0
  rw [n 4 3, n 1 0, n 6 5]
  simp only [inner_neg_left, inner_neg_right, neg_eq_zero]

/-- **Both strata of the core have an inward motion.** -/
theorem hasInwardMotion_of_clause (F : S0xFac Shape.nF fS x) :
    ∀ C ∈ [rectClause, rectClause'], ¬ HoldsW (rhoW (geoF F)) C → HasInwardMotion (univ.image x) := by
  intro C hC h
  have hx := inj_of_fac F
  have n0 : ∀ (t : Fin 6) (a b : Fin 7), a ∉ f02 t → b ∈ f02 t → F.N t ≠ 0 := by
    intro t a b ha hb h0
    have := fn F t ha hb
    rw [h0, inner_zero_left] at this; exact lt_irrefl _ this
  rcases List.mem_cons.1 hC with rfl | hC
  · refine hasInwardMotion_of_rectPos hx (nB := F.N 1) (nC := F.N 2) (nD := F.N 3) (nF := F.N 5) ?_ (fz F 1 (by decide) (by decide))
      (n0 1 2 0 (by decide) (by decide)) ?_ (n0 2 1 0 (by decide) (by decide)) ?_ (fn F 3 (by decide) (by decide))
      (fn F 3 (by decide) (by decide)) ?_ (n0 5 0 3 (by decide) (by decide)) ((rectClause_iff F).1 h)
    · exact fun i hi => fz F 1 ((by decide : ∀ i ∈ ({1, 4} : Finset (Fin 7)), i ∈ f02 1) i hi) (by decide)
    · exact fun i hi => fz F 2 ((by decide : ∀ i ∈ ({0, 3, 5} : Finset (Fin 7)), i ∈ f02 2) i hi) (by decide)
    · exact fun i hi => fz F 3 ((by decide : ∀ i ∈ ({1, 4, 6} : Finset (Fin 7)), i ∈ f02 3) i hi) (by decide)
    · exact fun i hi => fz F 5 ((by decide : ∀ i ∈ ({4, 5, 6} : Finset (Fin 7)), i ∈ f02 5) i hi) (by decide)
  · obtain rfl := List.mem_singleton.1 hC
    have e : univ.image x = univ.image (x ∘ sw) := by rw [← Finset.image_image, Finset.image_univ_equiv]
    rw [e]
    refine hasInwardMotion_of_rectPos (hx.comp sw.injective) (nB := F.N 1) (nC := F.N 3) (nD := F.N 2) (nF := F.N 5) ?_
      (fz F 1 (a := sw 3) (b := sw 0) (by decide) (by decide)) (n0 1 2 0 (by decide) (by decide)) ?_
      (n0 3 0 1 (by decide) (by decide)) ?_ (fn F 2 (a := sw 0) (b := sw 2) (by decide) (by decide))
      (fn F 2 (a := sw 5) (b := sw 2) (by decide) (by decide)) ?_ (n0 5 0 3 (by decide) (by decide)) ((rectClause'_iff F).1 h)
    · exact fun i hi => fz F 1 (b := sw 0) ((by decide : ∀ i ∈ ({1, 4} : Finset (Fin 7)), sw i ∈ f02 1) i hi) (by decide)
    · exact fun i hi => fz F 3 (b := sw 2) ((by decide : ∀ i ∈ ({0, 3, 5} : Finset (Fin 7)), sw i ∈ f02 3) i hi) (by decide)
    · exact fun i hi => fz F 2 (b := sw 2) ((by decide : ∀ i ∈ ({1, 4, 6} : Finset (Fin 7)), sw i ∈ f02 2) i hi) (by decide)
    · exact fun i hi => fz F 5 (b := sw 3) ((by decide : ∀ i ∈ ({4, 5, 6} : Finset (Fin 7)), sw i ∈ f02 5) i hi) (by decide)

end Minimality.H02.SAT
