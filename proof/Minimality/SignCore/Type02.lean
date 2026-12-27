module
public import Minimality.SignCore.Core02
public import Minimality.Type02X

@[expose] public section

/-!
# Type 02: the exceptions of the core

`RectPos x`: the facet `0235` is a rectangle, the edge `34` is perpendicular to it, and `01`, `56` are parallel to `34`
(as right angles in the planes of `0134` and `3456`).  At these positions no view of the core works; the corner wedge
`Frame7.wedge_rupert` does.  The symmetry `(0 1)(3 4)(5 6)` of the type gives the second family `RectPos (x ∘ sw)`.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.SignCore
open Minimality.CaseC18 (Frame7)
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

/-- **The exceptions have an inward motion.** -/
theorem hasInwardMotion_of_exception {N : ℕ → ℝ³} (hS : Solid faces (extend x) N) :
    ∀ c ∈ exceptions, c.Holds (vec (extend x) N) → HasInwardMotion (univ.image x) := by
  have fz := hS.inner_eq_zero
  have fn := hS.inner_neg
  have hN : ∀ t < 6, N t ≠ 0 := fun t ht => hS.normal_ne ht
  have all {S : Finset (Fin 7)} {t : ℕ} {b : Fin 7} (h : ∀ i ∈ S, (face faces t).has i = true)
      (hb : (face faces t).has b = true) : ∀ i ∈ S, ⟪N t, x i - x b⟫ = 0 :=
    fun i hi => fz t i b (h i hi) hb
  simp only [exceptions, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Condition.Holds,
    isZero_iff, Key.val]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact hasInwardMotion_of_rectPos hS.injective (nB := N 1) (nC := N 2) (nD := N 3) (nF := N 5)
      (all (by decide) (by decide)) (fz 1 3 0 (by decide) (by decide)) (hN 1 (by decide)) (all (by decide) (by decide))
      (hN 2 (by decide)) (all (by decide) (by decide)) (fn 3 0 2 (by decide) (by decide)) (fn 3 5 2 (by decide) (by decide))
      (all (by decide) (by decide)) (hN 5 (by decide)) ⟨h3, h2, h5, h4, h6, h1, h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have image : univ.image x = univ.image (x ∘ sw) := by rw [← Finset.image_image, Finset.image_univ_equiv]
    rw [image]
    refine hasInwardMotion_of_rectPos (hS.injective.comp sw.injective) (nB := N 1) (nC := N 3) (nD := N 2) (nF := N 5)
      (fun i hi => fz 1 (sw i) (sw 0) ((by decide : ∀ i ∈ ({1, 4} : Finset (Fin 7)), (face faces 1).has (sw i) = true) i hi) (by decide))
      (fz 1 (sw 3) (sw 0) (by decide) (by decide)) (hN 1 (by decide))
      (fun i hi => fz 3 (sw i) (sw 2) ((by decide : ∀ i ∈ ({0, 3, 5} : Finset (Fin 7)), (face faces 3).has (sw i) = true) i hi) (by decide))
      (hN 3 (by decide))
      (fun i hi => fz 2 (sw i) (sw 2) ((by decide : ∀ i ∈ ({1, 4, 6} : Finset (Fin 7)), (face faces 2).has (sw i) = true) i hi) (by decide))
      (fn 2 (sw 0) (sw 2) (by decide) (by decide)) (fn 2 (sw 5) (sw 2) (by decide) (by decide))
      (fun i hi => fz 5 (sw i) (sw 3) ((by decide : ∀ i ∈ ({4, 5, 6} : Finset (Fin 7)), (face faces 5).has (sw i) = true) i hi) (by decide))
      (hN 5 (by decide)) ?_
    have flip (a b : Fin 7) : x a - x b = -(x b - x a) := (neg_sub _ _).symm
    show ⟪x 1 - x 2, x 2 - x 6⟫ = 0 ∧ ⟪x 1 - x 2, x 1 - x 4⟫ = 0 ∧ ⟪x 2 - x 6, x 4 - x 6⟫ = 0 ∧ ⟪x 1 - x 4, x 4 - x 3⟫ = 0 ∧
      ⟪x 4 - x 3, x 4 - x 6⟫ = 0 ∧ ⟪x 1 - x 0, x 1 - x 4⟫ = 0 ∧ ⟪x 4 - x 6, x 6 - x 5⟫ = 0
    rw [flip 4 3, flip 1 0, flip 6 5]
    simp only [inner_neg_left, inner_neg_right, neg_eq_zero]
    exact ⟨h3, h2, h5, h4, h6, h1, h7⟩

/-- **Type 02: every realizing solid has an inward motion**, with no hypothesis on its position. -/
theorem hasInwardMotion_type02 {x : Fin 7 → ℝ³} (hR : RealizesFaces x (sevenTypeFaces 1)) : HasInwardMotion (univ.image x) :=
  hasInwardMotion_of_exceptions hasInwardMotion_of_exception hR

end Minimality.H02.SAT
