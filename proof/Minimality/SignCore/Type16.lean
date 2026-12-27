module

public import Minimality.SignCore.Core16
public import Minimality.RightSlide
public import Minimality.Type16
public import Minimality.Type16M
public import Minimality.Type29SAT.Nf

@[expose] public section

/-!
# Type 16: the exceptions of the core

* The first exception is no solid of its own: type 16 has the automorphism `sigma16`, which changes the sign of
  `[0126]` relative to the orientation, so the core is only about one of the two signs.
* At the others the solid moves by a slide (`Split.Slide.slide_walls`), in which some of its vertices stay on the
  boundary of the shadow. A quadrilateral is a rectangle, and the other three vertices lie behind it, in the slab
  between its perpendicular planes through two opposite sides (`hasInwardMotion_of_slide`). Among these positions
  are some for which no leaf applies.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.SignCore

namespace Minimality.H16.SAT
variable {x : Fin 7 → ℝ³}

/-- The Slide Lemma (`Split.Slide.slide_walls`) for a solid of type 16. The face `t` is a rectangle `a b b' a'`. The vertices `p` and `q` lie in
the planes perpendicular to it through `a b` and `a' b'`, and `m` between them. These three lie all on one side of the plane through `a a'`
or of that through `b b'`. -/
private theorem hasInwardMotion_of_slide {N : ℕ → ℝ³} (hS : Solid faces (extend x) N) {a b a' b' p q m : Fin 7} (t : ℕ)
    (ht : (face faces t).has a ∧ (face faces t).has b ∧ (face faces t).has a' ∧ (face faces t).has b' ∧
      (face faces t).has p = false ∧ (face faces t).has q = false ∧ (face faces t).has m = false ∧ t < 8)
    (hne : a ≠ b ∧ a ≠ a') (hu : ∀ i, i = a ∨ i = b ∨ i = a' ∨ i = b' ∨ i = p ∨ i = q ∨ i = m)
    (ha : ⟪x b - x a, x a' - x a⟫ = 0) (hb : ⟪x b' - x b, x b - x a⟫ = 0) (ha' : ⟪x b' - x a', x a' - x a⟫ = 0)
    (hp : ⟪x p - x a, x a' - x a⟫ = 0) (hq : ⟪x q - x a', x a' - x a⟫ = 0)
    (hm : 0 < ⟪x m - x a, x a' - x a⟫) (hm' : ⟪x m - x a', x a' - x a⟫ < 0)
    (h : (0 < ⟪x p - x a, x b - x a⟫ ∧ 0 < ⟪x q - x a, x b - x a⟫ ∧ 0 < ⟪x m - x a, x b - x a⟫) ∨
      (⟪x p - x b, x b - x a⟫ < 0 ∧ ⟪x q - x b, x b - x a⟫ < 0 ∧ ⟪x m - x b, x b - x a⟫ < 0)) :
    HasInwardMotion (univ.image x) := by
  obtain ⟨ta, tb, ta', tb', tp, tq, tm, t8⟩ := ht
  have z := hS.inner_eq_zero t
  have n := hS.inner_neg t
  have hN : N t ≠ 0 := hS.normal_ne t8
  have he0 : x b - x a ≠ 0 := sub_ne_zero.2 fun h => hne.1 (hS.injective h).symm
  have hg0 : x a' - x a ≠ 0 := sub_ne_zero.2 fun h => hne.2 (hS.injective h).symm
  have flip (v : ℝ³) : ⟪v, -N t⟫ = -⟪N t, v⟫ := by rw [inner_neg_right, real_inner_comm]
  have shift (i j k : Fin 7) (v : ℝ³) : ⟪x i - x k, v⟫ = ⟪x i - x j, v⟫ + ⟪x j - x k, v⟫ := by
    rw [← inner_add_left, sub_add_sub_cancel]
  -- The face is a rectangle.
  have hb' : x b' - x a = (x b - x a) + (x a' - x a) := by
    refine sub_eq_zero.1 (eq_zero_of_orth3 he0 hg0 hN ha (by rw [real_inner_comm]; exact z b a tb ta) (by rw [real_inner_comm]; exact z a' a ta' ta) ?_ ?_ ?_)
    · rw [inner_sub_left, inner_add_left, shift b' b a, hb, real_inner_comm (x b - x a) (x a' - x a), ha]; ring
    · rw [inner_sub_left, inner_add_left, shift b' a' a, ha', ha]; ring
    · rw [real_inner_comm, inner_sub_right, inner_add_right, z b' a tb' ta, z b a tb ta, z a' a ta' ta]; ring
  have hgg : 0 < ⟪x a' - x a, x a' - x a⟫ := real_inner_self_pos.2 hg0
  have gb' : ⟪x b' - x a, x a' - x a⟫ = ⟪x a' - x a, x a' - x a⟫ := by rw [shift b' a' a, ha', zero_add]
  have gq : ⟪x q - x a, x a' - x a⟫ = ⟪x a' - x a, x a' - x a⟫ := by rw [shift q a' a, hq, zero_add]
  have gm : ⟪x m - x a, x a' - x a⟫ < ⟪x a' - x a, x a' - x a⟫ := by rw [shift m a' a]; linarith
  have deep (i : Fin 7) (hi : 0 < ⟪x i - x a, -N t⟫) : i = p ∨ i = q ∨ i = m := by
    rw [flip] at hi
    rcases hu i with rfl | rfl | rfl | rfl | h
    · linarith [z i i ta ta]
    · linarith [z i a tb ta]
    · linarith [z i a ta' ta]
    · linarith [z i a tb' ta]
    · exact h
  refine Split.Slide.slide_walls x a b a' b' p q (x b - x a) (x a' - x a) (-N t) _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl hb'
    he0 hg0 (neg_ne_zero.2 hN) ha (by rw [flip, z b a tb ta, neg_zero]) (by rw [flip, z a' a ta' ta, neg_zero]) ?_ ?_ ?_ hp ?_ ?_ gq ?_ ?_
  · intro i h1 h2 h3 h4
    rw [flip]
    rcases hu i with h | h | h | h | rfl | rfl | rfl
    · exact absurd h h1
    · exact absurd h h2
    · exact absurd h h3
    · exact absurd h h4
    · linarith [n i a tp ta]
    · linarith [n i a tq ta]
    · linarith [n i a tm ta]
  · intro i
    rcases hu i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [sub_self, inner_zero_left]; exact ⟨le_rfl, hgg.le⟩
    · rw [ha]; exact ⟨le_rfl, hgg.le⟩
    · exact ⟨hgg.le, le_rfl⟩
    · rw [gb']; exact ⟨hgg.le, le_rfl⟩
    · rw [hp]; exact ⟨le_rfl, hgg.le⟩
    · rw [gq]; exact ⟨hgg.le, le_rfl⟩
    · exact ⟨hm.le, gm.le⟩
  · rw [flip]; linarith [n p a tp ta]
  · intro i hi h0
    rcases deep i hi with rfl | rfl | rfl
    · rfl
    · exact absurd h0 (by rw [gq]; exact hgg.ne')
    · exact absurd h0 hm.ne'
  · rw [flip]; linarith [n q a tq ta]
  · intro i hi h0
    rcases deep i hi with rfl | rfl | rfl
    · rw [hp] at h0; exact absurd h0 hgg.ne
    · rfl
    · exact absurd h0 gm.ne
  · refine h.imp (fun h i hi => ?_) (fun h i hi => ?_)
    · rcases deep i hi with rfl | rfl | rfl
      exacts [h.1, h.2.1, h.2.2]
    · rw [shift i b a]
      rcases deep i hi with rfl | rfl | rfl
      · linarith [h.1]
      · linarith [h.2.1]
      · linarith [h.2.2]

/-! ### The symmetry -/

/-- The bracket `[a b c d]`. -/
noncomputable def br16 (y : Fin 7 → ℝ³) (a b c d : Fin 7) : ℝ := det3 (y b - y a) (y c - y a) (y d - y a)

private theorem br16_mir (y : Fin 7 → ℝ³) (a b c d : Fin 7) : br16 (fun i => H29.SAT.mir (y i)) a b c d = -br16 y a b c d := H29.SAT.mir_br _ _ _ _

/-- `sigma16` preserves `[0126]` and reverses the orientation, which is the sign of `[3056]`. -/
private theorem br16_sigma (y : Fin 7 → ℝ³) : br16 (y ∘ sigma16) 0 1 2 6 = br16 y 0 1 2 6 ∧ br16 (y ∘ sigma16) 3 0 5 6 = -br16 y 3 0 5 6 := by
  simp only [br16, det3_expand, Function.comp, sigma16, PiLp.sub_apply, Matrix.cons_val]
  constructor <;> ring

private theorem orientation {N : ℕ → ℝ³} (hS : Solid faces (extend x) N) : br16 x 3 0 5 6 < 0 := by
  have h := detNames_sound hS (8 * 0 + 3) (8 * 3 + 5) (8 * 3 + 6)
  have h : SignType.sign (det3 (vec (extend x) N (8 * 0 + 3)) (vec (extend x) N (8 * 3 + 5)) (vec (extend x) N (8 * 3 + 6))) = -1 * SignType.sign (1 : ℝ) :=
    h (-1, .one) (by rw [show detNames faces (8 * 0 + 3) (8 * 3 + 5) (8 * 3 + 6) = [(-1, .one)] from rfl]; exact List.mem_singleton_self _)
  have e (a b : Fin 7) := vec_extend (y := x) (N := N) a b
  rw [show vec (extend x) N (8 * 0 + 3) = _ from e 0 3, show vec (extend x) N (8 * 3 + 5) = _ from e 3 5, show vec (extend x) N (8 * 3 + 6) = _ from e 3 6, sign_one, mul_one,
    sign_eq_neg_one_iff] at h
  refine lt_of_eq_of_lt ?_ h
  simp only [br16, det3_expand, PiLp.sub_apply]; ring

theorem _root_.Minimality.Type16.realizesFaces (T : Type16 x) : RealizesFaces x (sevenTypeFaces 15) := by
  have one {S : Finset (Fin 7)} (F : Face16 x S) : ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ S → φ (x i) = 0) ∧ (i ∉ S → φ (x i) < 0) := by
    refine ⟨(innerₗ ℝ³ F.N).toAffineMap + AffineMap.const ℝ ℝ³ (F.f 0), fun i => ?_⟩
    have h := F.hN (x i) 0
    rw [sub_zero] at h
    have e : ((innerₗ ℝ³ F.N).toAffineMap + AffineMap.const ℝ ℝ³ (F.f 0)) (x i) = F.f (x i) := by simp [← h]
    rw [e]; exact ⟨F.zero i, F.neg i⟩
  intro f hf
  have hf : f ∈ [{0, 2, 3, 5}, {1, 3, 5, 6}, {0, 2, 4}, {0, 3, 6}, {0, 4, 6}, {1, 4, 5}, {1, 4, 6}, {2, 4, 5}] :=
    (show sevenTypeFaces 15 ⊆ _ by decide) hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [one T.q0235, one T.q1356, one T.t024, one T.t036, one T.t046, one T.t145, one T.t146, one T.t245]

/-- **The exceptions other than the first have an inward motion.** -/
private theorem hasInwardMotion_of_exception {N : ℕ → ℝ³} (hS : Solid faces (extend x) N) :
    ∀ c ∈ exceptions.tail, c.Holds (vec (extend x) N) → HasInwardMotion (univ.image x) := by
  simp only [exceptions, List.tail_cons, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Condition.Holds,
    isZero_iff, isPos_iff, isNeg_iff, Key.val]
  -- Every condition of the lemma is one of the exception, up to signs and the order of the factors.
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1 : 0 < ⟪x 0 - x 5, x 1 - x 5⟫, h2 : ⟪x 0 - x 6, x 1 - x 6⟫ = 0, h3 : 0 < ⟪x 1 - x 2, x 1 - x 6⟫, h4 : ⟪x 1 - x 4, x 1 - x 6⟫ = 0,
      h5 : ⟪x 1 - x 5, x 1 - x 6⟫ = 0, h6 : 0 < ⟪x 1 - x 5, x 2 - x 5⟫, h7 : ⟪x 1 - x 5, x 3 - x 5⟫ = 0, h8 : 0 < ⟪x 1 - x 5, x 4 - x 5⟫,
      h9 : 0 < ⟪x 1 - x 6, x 2 - x 6⟫, h10 : ⟪x 1 - x 6, x 3 - x 6⟫ = 0⟩
    refine hasInwardMotion_of_slide hS (a := 1) (b := 5) (a' := 6) (b' := 3) (p := 4) (q := 0) (m := 2) 1 (by decide) (by decide) (by decide)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inr ⟨?_, ?_, ?_⟩) <;> simp only [inner_coords, PiLp.sub_apply] at * <;> linarith
  · rintro ⟨h1 : 0 < ⟪x 0 - x 1, x 0 - x 2⟫, h2 : ⟪x 0 - x 2, x 0 - x 3⟫ = 0, h3 : ⟪x 0 - x 2, x 0 - x 6⟫ = 0, h4 : 0 < ⟪x 0 - x 2, x 1 - x 2⟫,
      h5 : ⟪x 0 - x 2, x 2 - x 4⟫ = 0, h6 : ⟪x 0 - x 2, x 2 - x 5⟫ = 0, h7 : ⟪x 1 - x 2, x 2 - x 5⟫ < 0, h8 : 0 < ⟪x 2 - x 4, x 2 - x 5⟫,
      h9 : 0 < ⟪x 2 - x 5, x 2 - x 6⟫, h10 : ⟪x 2 - x 5, x 3 - x 5⟫ = 0⟩
    refine hasInwardMotion_of_slide hS (a := 2) (b := 5) (a' := 0) (b' := 3) (p := 4) (q := 6) (m := 1) 0 (by decide) (by decide) (by decide)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl ⟨?_, ?_, ?_⟩) <;> simp only [inner_coords, PiLp.sub_apply] at * <;> linarith
  · rintro ⟨h1 : 0 < ⟪x 0 - x 1, x 0 - x 2⟫, h2 : ⟪x 0 - x 2, x 0 - x 3⟫ = 0, h3 : ⟪x 0 - x 2, x 0 - x 6⟫ = 0, h4 : 0 < ⟪x 0 - x 2, x 1 - x 2⟫,
      h5 : ⟪x 0 - x 2, x 2 - x 4⟫ = 0, h6 : ⟪x 0 - x 2, x 2 - x 5⟫ = 0, h7 : 0 < ⟪x 1 - x 5, x 2 - x 5⟫, h8 : ⟪x 2 - x 5, x 3 - x 5⟫ = 0,
      h9 : 0 < ⟪x 2 - x 5, x 4 - x 5⟫, h10 : ⟪x 2 - x 5, x 5 - x 6⟫ < 0⟩
    refine hasInwardMotion_of_slide hS (a := 2) (b := 5) (a' := 0) (b' := 3) (p := 4) (q := 6) (m := 1) 0 (by decide) (by decide) (by decide)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inr ⟨?_, ?_, ?_⟩) <;> simp only [inner_coords, PiLp.sub_apply] at * <;> linarith

private theorem hasInwardMotion_half (T : Type16 x) (h0 : 0 ≤ br16 x 3 0 5 6 * br16 x 0 1 2 6) : HasInwardMotion (univ.image x) := by
  refine hasInwardMotion_of_exceptions (fun {z N} hz hS => ?_) T.realizesFaces
  have h1 : 0 ≤ br16 z 3 0 5 6 * br16 z 0 1 2 6 := by
    rcases hz with rfl | rfl
    · exact h0
    · rwa [br16_mir, br16_mir, neg_mul_neg]
  -- The first exception says that `[0126]` is positive.
  rw [show exceptions = exceptions.head! :: exceptions.tail from rfl, List.forall_mem_cons]
  refine ⟨fun h => ?_, hasInwardMotion_of_exception hS⟩
  have h : det3 (z 0 - z 1) (z 0 - z 2) (z 0 - z 6) < 0 := isNeg_iff.1 (h _ List.mem_cons_self)
  have h2 : 0 < br16 z 0 1 2 6 := by
    refine lt_of_lt_of_eq (neg_pos.2 h) ?_
    simp only [br16, det3_expand, PiLp.sub_apply]; ring
  exact absurd h1 (mul_neg_of_neg_of_pos (orientation hS) h2).not_ge

/-- **Type 16: every realizing solid has an inward motion.** -/
theorem hasInwardMotion_type16 {x : Fin 7 → ℝ³} (T : Type16 x) : HasInwardMotion (univ.image x) := by
  rcases le_total 0 (br16 x 3 0 5 6 * br16 x 0 1 2 6) with h | h
  · exact hasInwardMotion_half T h
  · have := hasInwardMotion_half T.sigma (by rw [(br16_sigma x).1, (br16_sigma x).2]; linarith)
    rwa [image_sigma16] at this

end Minimality.H16.SAT
