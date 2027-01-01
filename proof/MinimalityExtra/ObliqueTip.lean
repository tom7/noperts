module

public import MinimalityExtra.EdgeShadow
public import MinimalityExtra.ParallelTrianglesPassages
public import MinimalityExtra.RightAngledTip
public import MinimalityExtra.CappedOctahedron.Statements2

/-!
# Two sides slide next to a tip

Proof of `TwoSidesSlideNextToATip`, the version of `TwoSidesSlideNextToARightAngledTip` for arbitrary angles at the tip.

The seven points are the tip `0`, the three edges `p 0`, `p 1`, `p 2`, and three points with the coordinates `q 0`, `q 1`, `q 2` in this basis. The view is `p 0 + t p 1`, tilted a little toward `p 2`. Whether the shadow is a pentagon depends only
on the coordinates, so `RightAngledTip.Pentagon` is used as it is. For the inner products write `p 2 = n - w p 0 - v p 1`, where `n` is perpendicular to `p 0` and `p 1`. The products of `p 0` and `p 1` are written with `t`, `r` and two more
numbers `s`, `α`. Then all conditions of `ThreefoldFace.isLocallyRupert_of_tilt` are polynomial identities.

- `Frame`: the inner products of the edges.
- `Slides`: the conditions. `of_slides`: they are sufficient, for a basis of positive orientation. `of_slides'`: for all bases.
- `slides_of_signs`: a list of simpler conditions, for numbers `q i j` between 0 and 1. Only two of the three inequalities of the test remain.
- `septopertM7_not_slides`: the SeptopertM7 does not satisfy the conditions.
- At the end there is an example with three obtuse angles at the tip. -/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.ObliqueTip

open ThreefoldEdge ThreefoldFace RightAngledTip
open TipPiercing hiding comb

/-! ## Inner products -/

/-- The products of the three edges: `p 0` and `p 1` have the products `t s` and `r t s` with the view `p 0 + t p 1`, and `p 2 + w p 0 + v p 1` is the altitude. -/
structure Frame (p : Fin 3 → ℝ³) (t r s α W w v : ℝ) : Prop where
  h0 : ⟪p 0, p 0⟫ = t * s + t ^ 2 * α
  h1 : ⟪p 1, p 1⟫ = r * s + α
  h01 : ⟪p 0, p 1⟫ = -(t * α)
  n0 : ⟪p 0, p 2 + w • p 0 + v • p 1⟫ = 0
  n1 : ⟪p 1, p 2 + w • p 0 + v • p 1⟫ = 0
  n2 : ⟪p 2 + w • p 0 + v • p 1, p 2 + w • p 0 + v • p 1⟫ = W

/-- The inner product in the coordinates. -/
def ob (t r s α W w v : ℝ) (a b : Fin 3 → ℝ) : ℝ :=
  (t * s + t ^ 2 * α) * (a 0 - w * a 2) * (b 0 - w * b 2) + (r * s + α) * (a 1 - v * a 2) * (b 1 - v * b 2) -
    t * α * ((a 0 - w * a 2) * (b 1 - v * b 2) + (a 1 - v * a 2) * (b 0 - w * b 2)) + W * a 2 * b 2

/-- `heightAboveSide` in the coordinates. -/
def sideHeight (t r s α W w v : ℝ) (a b u z : Fin 3 → ℝ) : ℝ :=
  ob t r s α W w v u (z - a) * ob t r s α W w v (b - a) (b - a) - ob t r s α W w v u (b - a) * ob t r s α W w v (b - a) (z - a)

section Frame

variable {p : Fin 3 → ℝ³} {t r s α W w v : ℝ} (hp : Frame p t r s α W w v)
include hp

theorem Frame.inner (a b : Fin 3 → ℝ) : ⟪comb p a, comb p b⟫ = ob t r s α W w v a b := by
  have h : ∀ a : Fin 3 → ℝ, comb p a = (a 0 - w * a 2) • p 0 + (a 1 - v * a 2) • p 1 + a 2 • (p 2 + w • p 0 + v • p 1) := fun a => by
    simp only [comb]; module
  have n0 := hp.n0
  have n1 := hp.n1
  have n2 := hp.n2
  rw [h a, h b]
  generalize p 2 + w • p 0 + v • p 1 = n at *
  simp only [ob, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (p 0) (p 1), real_inner_comm (p 0) n, real_inner_comm (p 1) n, hp.h0, hp.h1, hp.h01, n0, n1, n2]; ring

theorem Frame.height (a b u z : Fin 3 → ℝ) : heightAboveSide (comb p a) (comb p b) (comb p u) (comb p z) = sideHeight t r s α W w v a b u z := by
  have h : ∀ a b u z : ℝ³, heightAboveSide a b u z = ⟪u, z - a⟫ * ⟪b - a, b - a⟫ - ⟪u, b - a⟫ * ⟪b - a, z - a⟫ := fun a b u z => by
    simp only [heightAboveSide, MinimalityExtra.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [h]; simp only [comb_sub, hp.inner, sideHeight]

theorem Frame.neg : Frame (fun i => -p i) t r s α W w v := by
  have h : -p 2 + w • -p 0 + v • -p 1 = -(p 2 + w • p 0 + v • p 1) := by module
  constructor <;> simp only [h, inner_neg_neg]
  exacts [hp.h0, hp.h1, hp.h01, hp.n0, hp.n1, hp.n2]

end Frame

/-! ## Two sides slide -/

/-- The conditions for the sliding sides. -/
structure Slides (q : Fin 3 → Fin 3 → ℝ) (t r w v m a₀ a₁ b₀ b₁ S : ℝ) : Prop extends Pentagon q t where
  ha₀ : a₀ = q 0 0 + w * (1 - q 0 2)
  ha₁ : a₁ = q 0 1 + v * (1 - q 0 2)
  hb₀ : b₀ = q 1 0 + w * (1 - q 1 2)
  hb₁ : b₁ = q 1 1 + v * (1 - q 1 2)
  hS : S = t * b₀ - b₁
  r1 : r < 1
  T : 0 < 1 + t * r
  low : 0 < w + r * (1 + v)
  up : w + r * (1 + v) < a₀ + r * a₁
  l : 1 + (w + v) * q 1 2 ≤ q 1 0 + q 1 1
  one : m * (1 - q 1 2) * (b₀ + r * b₁ - (1 - q 1 2) * (w + r * (1 + v))) < S * (b₀ * (1 + v) - b₁ * w)
  two : 0 < S * (b₁ * (1 + w) - b₀ * v) + m * (1 - q 1 2) * (b₀ + r * b₁ - (1 - q 1 2) * (1 + w + r * v))
  three : (a₀ + a₁ - (1 + w + v)) * (b₀ + r * b₁) * ((a₁ - t * a₀) * (1 - q 1 2) + S * (1 - q 0 2)) <
    (1 - r) * (1 - q 0 2) * (S * (a₁ * b₀ - a₀ * b₁) + m * (1 - q 1 2) * ((1 - q 1 2) * (a₀ + r * a₁) - (1 - q 0 2) * (b₀ + r * b₁)))

/-- The point `x 4` is higher than `x 2`. This follows from the first two inequalities of the test. -/
theorem Slides.right {q : Fin 3 → Fin 3 → ℝ} {t r w v m a₀ a₁ b₀ b₁ S : ℝ} (H : Slides q t r w v m a₀ a₁ b₀ b₁ S) (hm : 0 < m) : 0 < b₀ + r * b₁ := by
  have P := H.toPentagon
  have r' := sub_pos.2 H.r1
  have top : 0 < 1 + w + r * v := by linarith [H.low]
  have mz := mul_pos hm P.z'
  -- the sum of the two inequalities
  have k : 0 < (1 + t) * (S * (b₀ + r * b₁)) - (1 - r) * S ^ 2 - (1 + t * r) * (m * (1 - q 1 2) * ((1 - q 1 2) * (1 - r))) := by
    refine lt_of_lt_of_eq (mul_pos H.T (add_pos H.two (sub_pos.2 H.one))) ?_
    rw [H.hS]; ring
  have k1 : 0 < S * (b₀ + r * b₁) := by
    refine (mul_pos_iff_of_pos_left P.t1).1 ?_
    linarith [mul_nonneg r'.le (sq_nonneg S), mul_pos H.T (mul_pos mz (mul_pos P.z' r'))]
  rcases mul_pos_iff.1 k1 with h | ⟨h1, h2⟩
  · exact h.2
  exfalso
  have e : S = t * q 1 0 - q 1 1 - t * (1 - q 1 2) + (1 - q 1 2) * (t * (1 + w) - v) := by rw [H.hS, H.hb₀, H.hb₁]; ring
  have h3 : t * (1 + w) - v < 0 := by
    have : 0 < (1 - q 1 2) * -(t * (1 + w) - v) := by linarith [P.E']
    linarith [(mul_pos_iff_of_pos_left P.z').1 this]
  have h4 : (1 + t * r) * (S * (b₁ * (1 + w) - b₀ * v) + m * (1 - q 1 2) * (b₀ + r * b₁ - (1 - q 1 2) * (1 + w + r * v))) =
      (t * (1 + w) - v) * (S * (b₀ + r * b₁)) - (1 + w + r * v) * S ^ 2 + (1 + t * r) * (m * (1 - q 1 2) * (b₀ + r * b₁) - m * (1 - q 1 2) * ((1 - q 1 2) * (1 + w + r * v))) := by
    rw [H.hS]; ring
  have h5 := mul_pos H.T H.two
  rw [h4] at h5
  have h6 := mul_neg_of_neg_of_pos h3 k1
  have h7 := mul_nonneg top.le (sq_nonneg S)
  have h8 := mul_neg_of_pos_of_neg H.T (sub_neg.2 ((mul_neg_of_pos_of_neg mz h2).trans (mul_pos mz (mul_pos P.z' top))))
  linarith

/-- Writes out the coordinates. -/
local macro "vals" : tactic => `(tactic|
  simp only [sideHeight, ob, dd, cs0, cs1, cs2, cs3, cs4, cs5, cs6, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])

/-- **Two sides slide**, for a basis of positive orientation. The number `r s + α (1 + r t)` is the squared area of the parallelogram of `p 0` and `p 1`, divided by the product `t s` of `p 0` and the view. -/
theorem of_slides {q : Fin 3 → Fin 3 → ℝ} {t r w v m a₀ a₁ b₀ b₁ S s α : ℝ} {p : Fin 3 → ℝ³} (H : Slides q t r w v m a₀ a₁ b₀ b₁ S) (hs : 0 < s) (hm : 0 < m) (hK : 0 < r * s + α * (1 + r * t))
    (hp : Frame p t r s α (m * (r * s + α * (1 + r * t))) w v) (hD : 0 < det3 (p 0) (p 1) (p 2)) : IsLocallyRupert (Finset.univ.image fun i => comb p (cs q i)) := by
  have hm' : ∀ i, comb p (cs q i) ∈ Finset.univ.image fun i => comb p (cs q i) := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hinj : ∀ i j, comb p (cs q i) ≠ comb p (cs q j) → i ≠ j := fun i j h e => h (e ▸ rfl)
  have side : ∀ i j, (∀ k, k ≠ i → k ≠ j → OnLeft q t i j k) → ∀ v ∈ Finset.univ.image fun i => comb p (cs q i),
      v ≠ comb p (cs q i) → v ≠ comb p (cs q j) → 0 < det3 (comb p (cs q j) - comb p (cs q i)) (v - comb p (cs q i)) (comb p ![1, t, 0]) ∨
        det3 (comb p (cs q j) - comb p (cs q i)) (v - comb p (cs q i)) (comb p ![1, t, 0]) = 0 ∧
          0 < det3 (comb p (cs q j) - comb p (cs q i)) (v - comb p (cs q i)) (comb p ![0, 0, 1]) := by
    intro i j h v hv v1 v2
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
    simp only [comb_sub, det3_comb]
    exact (h k (hinj _ _ v1) (hinj _ _ v2)).imp (mul_pos hD) fun h => ⟨by rw [h.1, mul_zero], mul_pos hD h.2⟩
  have P := H.toPentagon
  have ts := mul_pos P.t0 hs
  have right := H.right hm
  obtain ⟨-, rfl, rfl, rfl, rfl, rfl, r1, T, low, up, l, one, two, three⟩ := H
  refine isLocallyRupert_of_tilt (a := comb p (cs q 0)) (b := comb p (cs q 1)) (c := comb p (cs q 3)) (d := comb p (cs q 2)) (e := comb p (cs q 4))
    (u := comb p ![1, t, 0]) (w := comb p ![0, 0, 1]) (σ := 1) (hm' 0) (hm' 1) (hm' 3) (hm' 2) (hm' 4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons]
    exact ⟨side 0 1 P.side01, side 1 3 P.side13, side 3 2 P.side32, side 2 4 P.side24, side 4 0 P.side40, by simp⟩
  all_goals simp only [comb_sub, det3_comb, hp.inner, hp.height, one_mul]
  · exact mul_pos hD (lt_of_lt_of_eq (mul_pos P.z' P.t1) (by vals; ring))
  · exact lt_of_lt_of_eq (mul_pos ts (sub_pos.2 r1)) (by vals; ring)
  · exact lt_of_lt_of_eq (mul_pos ts (sub_pos.2 up)) (by vals; ring)
  · exact lt_of_lt_of_eq (mul_pos ts low) (by vals; ring)
  · exact lt_of_lt_of_eq (mul_pos ts right) (by vals; ring)
  · exact lt_of_lt_of_eq (mul_pos (mul_pos ts hK) (sub_pos.2 one)) (by vals; ring)
  · refine neg_pos.1 (lt_of_lt_of_eq (mul_pos (mul_pos ts hK) two) ?_)
    vals; ring
  · have k := mul_pos (mul_pos ts hK) P.t1
    rcases l.lt_or_eq with h | h
    · exact Or.inl (lt_of_lt_of_eq (mul_pos k (sub_pos.2 h)) (by vals; ring))
    · have L : 0 < t * s + r * s + α * (1 + t) ^ 2 := by
        have h1 : 0 < (1 + t * r) * (t * s + r * s + α * (1 + t) ^ 2) := by
          have : (1 + t * r) * (t * s + r * s + α * (1 + t) ^ 2) = (1 + t) ^ 2 * (r * s + α * (1 + r * t)) + t * s * (1 - r) ^ 2 := by ring
          rw [this]; exact add_pos (mul_pos (pow_pos P.t1 2) hK) (mul_pos ts (pow_pos (sub_pos.2 r1) 2))
        exact (mul_pos_iff_of_pos_left T).1 h1
      refine Or.inr ⟨Eq.trans ?_ (show t * s * (r * s + α * (1 + r * t)) * (1 + t) * (q 1 0 + q 1 1 - (1 + (w + v) * q 1 2)) = 0 by rw [← h, sub_self, mul_zero]),
        lt_of_lt_of_eq (mul_pos (mul_pos (mul_pos hm hK) P.z0) L) ?_⟩
      · vals; ring
      · vals; linear_combination (-(w + v) * (t * s) * (r * s + α * (1 + r * t))) * h
  · refine sub_pos.1 (lt_of_lt_of_eq (mul_pos hD (mul_pos (mul_pos P.t1 (mul_pos (mul_pos ts ts) hK)) (sub_pos.2 three))) ?_)
    vals; ring

/-- **Two sides slide**, for all bases, and with a shift. -/
theorem of_slides' {q : Fin 3 → Fin 3 → ℝ} {t r w v m a₀ a₁ b₀ b₁ S s α : ℝ} {p : Fin 3 → ℝ³} (a : ℝ³) (H : Slides q t r w v m a₀ a₁ b₀ b₁ S) (hs : 0 < s) (hm : 0 < m) (hK : 0 < r * s + α * (1 + r * t))
    (hp : Frame p t r s α (m * (r * s + α * (1 + r * t))) w v) (hD : det3 (p 0) (p 1) (p 2) ≠ 0) : IsLocallyRupert (Finset.univ.image fun i => a + comb p (cs q i)) := by
  have h : IsLocallyRupert (Finset.univ.image fun i => comb p (cs q i)) := by
    rcases lt_or_gt_of_ne hD with hD | hD
    · refine of_neg ?_
      have := of_slides H hs hm hK hp.neg (by rw [det_neg]; linarith)
      convert this using 3 with i
      simp only [comb]; module
    · exact of_slides H hs hm hK hp hD
  have h1 := isLocallyRupert_image_add a _ h
  rwa [Finset.image_image] at h1

/-- The squared area of the parallelogram of two independent vectors. -/
theorem area_pos {a b c : ℝ³} (h : LinearIndependent ℝ ![a, b, c]) : 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  have ha : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.2 (h.ne_zero 0)) 2
  have hz : ⟪a, b⟫ • a - ‖a‖ ^ 2 • b ≠ 0 := fun e => by
    have := (Fintype.linearIndependent_iff.1 h) ![⟪a, b⟫, -‖a‖ ^ 2, 0] (by rw [Fin.sum_univ_three, ← e]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
    linarith
  have h2 : ‖⟪a, b⟫ • a - ‖a‖ ^ 2 • b‖ ^ 2 = ‖a‖ ^ 2 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  exact (mul_pos_iff_of_pos_left ha).1 (h2 ▸ pow_pos (norm_pos_iff.2 hz) 2)

theorem _root_.MinimalityExtra.twoSidesSlideNextToATip : TwoSidesSlideNextToATip := by
  intro x q u n t r w v m C E a₀ a₁ b₀ b₁ S hq hli hu hA hr hn n0 n1 hm hC hE ha₀ ha₁ hb₀ hb₁ hS ⟨t0, y0, y1, z0, z1, c, e, s01, s13, s32, s24, s40⟩ ⟨r1, low, up, l⟩ one two three
  have hD := area_pos hli
  have hn' : n ≠ 0 := fun h => by
    have := (Fintype.linearIndependent_iff.1 hli) ![w, v, 1] (by rw [Fin.sum_univ_three, ← h, hn]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module) 2
    simp at this
  have hdet := Minimality.EdgeShadow.det3_ne_zero_of_linearIndependent hli
  rw [Minimality.det3_expand] at hdet
  have hm0 : 0 < m := (mul_pos_iff_of_pos_right hD).1 (hm ▸ mul_pos (pow_pos (norm_pos_iff.2 hn') 2) hA)
  have hT : 0 < 1 + t * r := by
    have hu0 : u ≠ 0 := fun h => by rw [h, inner_zero_right] at hA; exact hA.false
    refine (mul_pos_iff_of_pos_right hA).1 (lt_of_lt_of_eq (pow_pos (norm_pos_iff.2 hu0) 2) ?_)
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [hu]
    rw [inner_add_left, real_inner_smul_left, hr]; ring
  subst hC hE
  have H : Slides q t r w v m a₀ a₁ b₀ b₁ S := ⟨⟨t0, y0, y1, z0, z1, c, e, s01, s13, s32, s24, s40⟩, ha₀, ha₁, hb₀, hb₁, hS, r1, hT, low, up, l, one, two, three⟩
  have hP : ∀ i, x 6 + comb (fun l => ![x 0, x 1, x 2] l - x 6) (cs q i) = x i := points hq
  have e0 : ⟪x 0 - x 6, u⟫ = ‖x 0 - x 6‖ ^ 2 + t * ⟪x 0 - x 6, x 1 - x 6⟫ := by rw [hu, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have e1 : ⟪x 1 - x 6, u⟫ = ⟪x 0 - x 6, x 1 - x 6⟫ + t * ‖x 1 - x 6‖ ^ 2 := by
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
  generalize ⟪x 0 - x 6, u⟫ = A at *
  rw [hr] at e1
  have tn := t0.ne'
  -- the squared area, divided by `A`
  have hK : (r * (A / t) + -⟪x 0 - x 6, x 1 - x 6⟫ / t * (1 + r * t)) * A = ‖x 0 - x 6‖ ^ 2 * ‖x 1 - x 6‖ ^ 2 - ⟪x 0 - x 6, x 1 - x 6⟫ ^ 2 := by
    field_simp
    linear_combination (r * A - ⟪x 0 - x 6, x 1 - x 6⟫) * e0 + ‖x 0 - x 6‖ ^ 2 * e1
  have hK0 : 0 < r * (A / t) + -⟪x 0 - x 6, x 1 - x 6⟫ / t * (1 + r * t) := (mul_pos_iff_of_pos_right hA).1 (hK ▸ hD)
  have g0 : ‖x 0 - x 6‖ ^ 2 = t * (A / t) + t ^ 2 * (-⟪x 0 - x 6, x 1 - x 6⟫ / t) := by field_simp; linear_combination -e0
  have g1 : ‖x 1 - x 6‖ ^ 2 = r * (A / t) + -⟪x 0 - x 6, x 1 - x 6⟫ / t := by field_simp; linear_combination -e1
  have g01 : ⟪x 0 - x 6, x 1 - x 6⟫ = -(t * (-⟪x 0 - x 6, x 1 - x 6⟫ / t)) := by field_simp
  have gn : ‖n‖ ^ 2 = m * (r * (A / t) + -⟪x 0 - x 6, x 1 - x 6⟫ / t * (1 + r * t)) := mul_right_cancel₀ hA.ne' (by rw [mul_assoc, hK, hm])
  have := of_slides' (p := fun l => ![x 0, x 1, x 2] l - x 6) (s := A / t) (α := -⟪x 0 - x 6, x 1 - x 6⟫ / t) (x 6) H (div_pos hA t0) hm0 hK0
    ⟨(real_inner_self_eq_norm_sq _).trans g0, (real_inner_self_eq_norm_sq _).trans g1, g01, hn ▸ n0, hn ▸ n1, hn ▸ (real_inner_self_eq_norm_sq n).trans gn⟩ hdet
  simpa only [hP] using this

/-! ## Simpler conditions -/

/-- **Simpler conditions.** Suppose that `w`, `v` are not negative, that `r` is positive, that `q 0 1`, `q 1 0` are at most 1 and `q 1 1` is positive, and that `x 3` and `x 4` are not lower than `x 0` and `x 1` in the direction of the altitude from the
tip in the face `x 0`, `x 1`, `x 6`. Then the conditions on the heights hold, and the second inequality of the test. Only the first and the last one remain. -/
theorem slides_of_signs {q : Fin 3 → Fin 3 → ℝ} {t r w v m : ℝ} (P : Pentagon q t) (hw : 0 ≤ w) (hv : 0 ≤ v) (r0 : 0 < r) (r1 : r < 1) (hm : 0 < m)
    (x1 : q 0 1 < 1) (x0 : q 1 0 ≤ 1) (d1 : 0 < q 1 1) (h : 1 + (w + v) * q 0 2 ≤ q 0 0 + q 0 1) (l : 1 + (w + v) * q 1 2 ≤ q 1 0 + q 1 1)
    {a₀ a₁ b₀ b₁ S : ℝ} (ha₀ : a₀ = q 0 0 + w * (1 - q 0 2)) (ha₁ : a₁ = q 0 1 + v * (1 - q 0 2)) (hb₀ : b₀ = q 1 0 + w * (1 - q 1 2)) (hb₁ : b₁ = q 1 1 + v * (1 - q 1 2)) (hS : S = t * b₀ - b₁) (S0 : 0 < S)
    (one : m * (1 - q 1 2) * (b₀ + r * b₁ - (1 - q 1 2) * (w + r * (1 + v))) < S * (b₀ * (1 + v) - b₁ * w))
    (three : (a₀ + a₁ - (1 + w + v)) * (b₀ + r * b₁) * ((a₁ - t * a₀) * (1 - q 1 2) + S * (1 - q 0 2)) <
      (1 - r) * (1 - q 0 2) * (S * (a₁ * b₀ - a₀ * b₁) + m * (1 - q 1 2) * ((1 - q 1 2) * (a₀ + r * a₁) - (1 - q 0 2) * (b₀ + r * b₁)))) :
    Slides q t r w v m a₀ a₁ b₀ b₁ S := by
  have vy := mul_nonneg hv P.y0.le
  have vz := mul_nonneg hv P.z0.le
  have wz := mul_nonneg hw P.z0.le
  have rd := mul_pos r0 d1
  refine ⟨P, ha₀, ha₁, hb₀, hb₁, hS, r1, by linarith [mul_pos P.t0 r0], by linarith [mul_pos r0 (show 0 < 1 + v by linarith)], ?_, l, one, ?_, three⟩
  · have := mul_pos (sub_pos.2 r1) (show 0 < q 0 0 - w * q 0 2 by linarith)
    have := mul_nonneg r0.le (sub_nonneg.2 h)
    subst ha₀ ha₁; linarith
  · have k1 : 0 ≤ b₁ * (1 + w) - b₀ * v := by
      have h1 := mul_nonneg hv (sub_nonneg.2 x0)
      have h2 := mul_nonneg hw d1.le
      subst hb₀ hb₁; linarith
    have k2 : 0 < b₀ + r * b₁ - (1 - q 1 2) * (1 + w + r * v) := by
      have h3 : 0 < t * (q 1 0 + q 1 2 - 1) := by linarith [P.E]
      have h4 := (mul_pos_iff_of_pos_left P.t0).1 h3
      subst hb₀ hb₁; linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg S0.le k1) (mul_pos (mul_pos hm P.z') k2)

/-- The SeptopertM7 satisfies the conditions for no view: The last inequality is false for all `r`. The three edges are perpendicular and have the same length, so `t = r`, `w = v = 0` and `m = 1`. -/
theorem septopertM7_not_slides (r a₀ a₁ b₀ b₁ S : ℝ) : ¬ Slides (sym (2 / 7) (11 / 14)) r r 0 0 1 a₀ a₁ b₀ b₁ S := fun H => by
  have h := H.three
  have r0 := H.low
  have r1 := H.r1
  obtain ⟨-, rfl, rfl, rfl, rfl, rfl, -⟩ := H
  simp only [sym, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  linarith [sq_nonneg (r - 57 / 89)]

/-! ## An example -/

/-- The tip is `0`, and all three angles there are obtuse. The coordinates in the basis of the edges are `1 / 10` and `19 / 20`. -/
noncomputable def obtuse : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[-1 / 8, 1, 0], !₂[-7 / 400, -1 / 50, 1], !₂[-283 / 8000, 931 / 1000, 19 / 20], !₂[7367 / 8000, 81 / 1000, 19 / 20], !₂[1659 / 2000, 237 / 250, 1 / 10], 0]

theorem obtuse_angles : ⟪obtuse 0 - obtuse 6, obtuse 1 - obtuse 6⟫ < 0 ∧ ⟪obtuse 0 - obtuse 6, obtuse 2 - obtuse 6⟫ < 0 ∧ ⟪obtuse 1 - obtuse 6, obtuse 2 - obtuse 6⟫ < 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [obtuse, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

/-- The conditions of `TwoSidesSlideNextToATip` can hold together for oblique angles. Here `t = 1 / 2` and `w = v = 1 / 50`. -/
theorem obtuse_isLocallyRupert : IsLocallyRupert (Finset.univ.image obtuse) := by
  refine twoSidesSlideNextToATip obtuse (sym (1 / 10) (19 / 20)) !₂[15 / 16, 1 / 2, 0] !₂[0, 0, 1] (1 / 2) (49 / 120) (1 / 50) (1 / 50) (15 / 16) (9 / 10) (3 / 8) (101 / 1000) (951 / 1000) (951 / 1000) (101 / 1000) (749 / 2000)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> ext j <;> fin_cases j <;> simp [obtuse, sym, Fin.sum_univ_three] <;> norm_num
  · refine ParallelTriangles.linearIndependent_of_det3 ?_
    simp [obtuse, MinimalityExtra.det3]
  · ext j; fin_cases j <;> simp [obtuse]; norm_num
  · simp [obtuse, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [obtuse, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · ext j; fin_cases j <;> simp [obtuse] <;> norm_num
  · simp [obtuse, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [obtuse, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [obtuse, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num [sym]

end MinimalityExtra.ObliqueTip

