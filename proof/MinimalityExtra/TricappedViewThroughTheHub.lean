module

public import MinimalityExtra
public import MinimalityExtra.CapAgainstBase
public import MinimalityExtra.FourViews
public import MinimalityExtra.OuterFaceOrder
public import MinimalityExtra.NextToAHubEdge
public import MinimalityExtra.CapNotBeyondTheMiddleCorner
public import MinimalityExtra.TricappedWithACapBelowASlope
public import MinimalityExtra.TricappedInequalities.Statements2

/-!
# A quadrilateral view through the hub of a tetrahedron with three caps

* `hub_alg`: The inequality behind the lemma.
* `hub_quad`, `hub_quad_closed`: In the views of a cell the two caps are not lower than the hub and the third corner of the base, if the solid is not locally Rupert. The closed cell too, if the cell is not empty.
* `tricappedWithQuadViewThroughHubLocally`: The theorem.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval

namespace Minimality.HubQuad

/-! ### Algebra -/

/-- `I`, `J`, `K` are the heights of the corners `i`, `j`, `k`, and `V` is the square of the length of the view. The two caps cannot both be at or below the hub and the corner `k`. -/
theorem hub_alg {d₁ d₂ b₁₂ b₂₁ b₁₃ b₂₃ a c I J K V : ℝ} (d1 : 0 < d₁) (d2 : 0 < d₂) (b1 : 0 < b₁₂) (b2 : 0 < b₂₁) (b3 : 0 ≤ b₁₃) (b4 : 0 ≤ b₂₃)
    (t : d₁ * d₂ < b₁₂ * b₂₁) (a0 : 0 < a) (c0 : 0 < c) (s : 1 ≤ a + c) (V0 : 0 < V) (hK : K = a * I + c * J - V)
    (P0 : -d₁ * I + b₁₂ * J + b₁₃ * K ≤ 0) (Pk : -d₁ * I + b₁₂ * J + b₁₃ * K ≤ (1 - d₁ + b₁₂ + b₁₃) * K)
    (Q0 : b₂₁ * I - d₂ * J + b₂₃ * K ≤ 0) (Qk : b₂₁ * I - d₂ * J + b₂₃ * K ≤ (1 - d₂ + b₂₁ + b₂₃) * K) : False := by
  have solve : ∀ X Y k : ℝ, 0 ≤ k → b₁₂ * Y + k ≤ d₁ * X → b₂₁ * X + k ≤ d₂ * Y → X ≤ 0 ∧ (0 < k → X < 0) := by
    intro X Y k k0 h1 h2
    have e : (b₁₂ * b₂₁ - d₁ * d₂) * X ≤ -((b₁₂ + d₂) * k) := by
      linarith only [mul_le_mul_of_nonneg_left h1 d2.le, mul_le_mul_of_nonneg_left h2 b1.le]
    have g := sub_pos.2 t
    constructor
    · by_contra h
      linarith only [e, mul_pos g (not_le.1 h), mul_nonneg (add_pos b1 d2).le k0]
    · intro kp
      by_contra h
      linarith only [e, mul_nonneg g.le (not_lt.1 h), mul_pos (add_pos b1 d2) kp]
  have solve' : ∀ X Y k : ℝ, 0 ≤ k → b₂₁ * Y + k ≤ d₂ * X → b₁₂ * X + k ≤ d₁ * Y → X ≤ 0 ∧ (0 < k → X < 0) := by
    intro X Y k k0 h1 h2
    have e : (b₁₂ * b₂₁ - d₁ * d₂) * X ≤ -((b₂₁ + d₁) * k) := by
      linarith only [mul_le_mul_of_nonneg_left h1 d1.le, mul_le_mul_of_nonneg_left h2 b2.le]
    have g := sub_pos.2 t
    constructor
    · by_contra h
      linarith only [e, mul_pos g (not_le.1 h), mul_nonneg (add_pos b2 d1).le k0]
    · intro kp
      by_contra h
      linarith only [e, mul_nonneg g.le (not_lt.1 h), mul_pos (add_pos b2 d1) kp]
  rcases le_or_gt 0 K with k | k
  · have h1 : b₁₂ * J + 0 ≤ d₁ * I := by linarith only [P0, mul_nonneg b3 k]
    have h2 : b₂₁ * I + 0 ≤ d₂ * J := by linarith only [Q0, mul_nonneg b4 k]
    have hI := (solve I J 0 le_rfl h1 h2).1
    have hJ := (solve' J I 0 le_rfl h2 h1).1
    linarith only [hK, k, V0, mul_nonpos_of_nonneg_of_nonpos a0.le hI, mul_nonpos_of_nonneg_of_nonpos c0.le hJ]
  · have h1 : b₁₂ * (J - K) + -K ≤ d₁ * (I - K) := by linarith only [Pk]
    have h2 : b₂₁ * (I - K) + -K ≤ d₂ * (J - K) := by linarith only [Qk]
    have hI := (solve _ _ _ (neg_nonneg.2 k.le) h1 h2).2 (neg_pos.2 k)
    have hJ := (solve' _ _ _ (neg_nonneg.2 k.le) h2 h1).2 (neg_pos.2 k)
    linarith only [hK, V0, mul_neg_of_pos_of_neg a0 hI, mul_neg_of_pos_of_neg c0 hJ,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 s) k.le]

/-! ### The cell and the two kinds of sides -/

/-- The cell of views. The view is `a (x i - x 0) + c (x j - x 0) - (x k - x 0)`. -/
structure Cell (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (i j k : Fin 7) (a c : ℝ) : Prop where
  a0 : 0 < a
  c0 : 0 < c
  wi : a < d i * (a + c - 1)
  wj : c < d j * (a + c - 1)
  ni : b i k * a < d i
  nj : b j k * c < d j
  ki : d k * a < b k i
  kj : d k * c < b k j

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7} {a c : ℝ}

theorem Cell.swap (C : Cell d b i j k a c) : Cell d b j i k c a :=
  ⟨C.c0, C.a0, by rw [add_comm c]; exact C.wj, by rw [add_comm c]; exact C.wi, C.nj, C.ni, C.kj, C.ki⟩

theorem Cell.sum (H : Tent x d b i j k p q r) (C : Cell d b i j k a c) : 1 < a + c := by
  by_contra h
  linarith only [C.wi, C.a0, mul_nonpos_of_nonneg_of_nonpos H.ci.d0.le (sub_nonpos.2 (not_lt.1 h))]

noncomputable def vw (x : Fin 7 → ℝ³) (i j k : Fin 7) (a c : ℝ) : ℝ³ := a • (x i - x 0) + c • (x j - x 0) - (x k - x 0)

theorem vw_swap : vw x j i k c a = vw x i j k a c := by simp only [vw]; abel

theorem vw_eq : vw x i j k a c = -view x i k j a c := by simp only [vw, view]; abel

theorem vw_ne (H : Tent x d b i j k p q r) : vw x i j k a c ≠ 0 := by
  rw [vw_eq]; exact neg_ne_zero.2 (H.rot.rot.swap.view_ne a c)

theorem form (H : Tent x d b i j k p q r) (a c y z : ℝ) : ∃ m : ℝ³, ⟪m, vw x i j k a c⟫ = 0 ∧ ⟪m, x i - x 0⟫ = y ∧ ⟪m, x j - x 0⟫ = z ∧
    ⟪m, x k - x 0⟫ = a * y + c * z ∧
    D d b i j k * ⟪m, x p - x 0⟫ = (b i k * a - d i) * y + (b i k * c + b i j) * z ∧
    D d b j i k * ⟪m, x q - x 0⟫ = (b j i + b j k * a) * y + (b j k * c - d j) * z ∧
    D d b k i j * ⟪m, x r - x 0⟫ = (b k i - d k * a) * y + (b k j - d k * c) * z := by
  obtain ⟨m, m0, mi, mj, mk, mp, mr, mq⟩ := H.rot.rot.swap.form a c y z
  refine ⟨m, by rw [vw_eq, inner_neg_right, m0, neg_zero], mi, mj, mk, ?_, mq, mr⟩
  rw [D_symm]; exact mp

/-- The side from the hub to the cap `p`. -/
theorem side_hub (H : Tent x d b i j k p q r) (C : Cell d b i j k a c) : Side x (vw x i j k a c) 0 p := by
  have Y := add_pos (mul_pos H.ci.b1 C.c0) H.ci.b0
  have X := sub_pos.2 C.ni
  obtain ⟨m, m0, mi, mj, mk, mp, mq, mr⟩ := form H a c (-(b i k * c + b i j)) (-(d i - b i k * a))
  have W : 0 ≤ d j - b j k * c := by linarith only [C.nj]
  have t1 : (d j - b j k * c) * (d i - b i k * a) ≤ d j * d i :=
    mul_le_mul (by linarith only [mul_nonneg H.cj.b1.le C.c0.le]) (by linarith only [mul_nonneg H.ci.b1.le C.a0.le]) X.le H.cj.d0.le
  have t2 : b j i * b i j ≤ (b j i + b j k * a) * (b i k * c + b i j) :=
    mul_le_mul (by linarith only [mul_nonneg H.cj.b1.le C.a0.le]) (by linarith only [mul_nonneg H.ci.b1.le C.c0.le]) H.ci.b0.le
      (add_pos H.cj.b0 (mul_pos H.cj.b1 C.a0)).le
  have R := mul_pos (sub_pos.2 C.ki) Y
  have S := mul_pos (sub_pos.2 C.kj) X
  refine side_of (M := 0) m0 (by simp) ?_ (H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · have : D d b i j k * ⟪m, x p - x 0⟫ = 0 := by rw [mp]; ring
    exact (mul_eq_zero.1 this).resolve_left H.ci.D0.ne'
  all_goals intro h1 h2
  · exact absurd rfl h1
  · rw [mi]; linarith only [Y]
  · rw [mj]; linarith only [X]
  · rw [mk]; linarith only [mul_pos C.a0 Y, mul_pos C.c0 X]
  · exact absurd rfl h2
  · exact lt_of H.cj.D0 mq (by linarith only [t1, t2, H.ij])
  · exact lt_of H.ck.D0 mr (by linarith only [R, S])

/-- The side from the cap `p` to the corner `k`. -/
theorem side_corner (H : Tent x d b i j k p q r) (C : Cell d b i j k a c) : Side x (vw x i j k a c) p k := by
  have s := sub_pos.2 (C.sum H)
  have den : 0 < a * b i j + c * d i := add_pos (mul_pos C.a0 H.ci.b0) (mul_pos C.c0 H.ci.d0)
  set y := (b i j * (1 - c) + c * (d i - 1)) / (a * b i j + c * d i) with hy
  set z := (d i * (1 - a) + a * (1 + b i j)) / (a * b i j + c * d i) with hz
  have ey : (1 - y) * (a * b i j + c * d i) = b i j * (a + c - 1) + c := by
    rw [hy, sub_mul, one_mul, div_mul_cancel₀ _ den.ne']; ring
  have ez : (1 - z) * (a * b i j + c * d i) = d i * (a + c - 1) - a := by
    rw [hz, sub_mul, one_mul, div_mul_cancel₀ _ den.ne']; ring
  have y1 : 0 < 1 - y := pos_of_mul_pos_left (by rw [ey]; exact add_pos (mul_pos H.ci.b0 s) C.c0) den.le
  have z1 : 0 < 1 - z := pos_of_mul_pos_left (by rw [ez]; exact sub_pos.2 C.wi) den.le
  have ek : a * y + c * z = 1 := by
    rw [hy, hz, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_one_iff_eq den.ne']; ring
  obtain ⟨m, m0, mi, mj, mk, mp, mq, mr⟩ := form H a c y z
  have ep : (b i k * a - d i) * y + (b i k * c + b i j) * z = D d b i j k := by
    rw [hy, hz, D, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff den.ne']; ring
  have eq' : (b j i + b j k * a) * y + (b j k * c - d j) * z = b j i * y - d j * z + b j k := by linear_combination b j k * ek
  have key : 0 < b j i * (1 - y) - d j * (1 - z) := by
    refine pos_of_mul_pos_left (b := a * b i j + c * d i) ?_ den.le
    have e : (b j i * (1 - y) - d j * (1 - z)) * (a * b i j + c * d i) =
        (b i j * b j i - d i * d j) * (a + c - 1) + b j i * c + d j * a := by linear_combination b j i * ey - d j * ez
    rw [e]
    exact add_pos (add_pos (mul_pos (sub_pos.2 H.ij) s) (mul_pos H.cj.b0 C.c0)) (mul_pos H.cj.d0 C.a0)
  refine side_of (M := 1) m0 ?_ (by rw [mk, ek]) (H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [ep] at mp
    exact mul_left_cancel₀ H.ci.D0.ne' (by rw [mp, mul_one])
  all_goals intro h1 h2
  · simp
  · rw [mi]; linarith only [y1]
  · rw [mj]; linarith only [z1]
  · exact absurd rfl h2
  · exact absurd rfl h1
  · rw [eq'] at mq
    exact lt_of H.cj.D0 mq (by simp only [D]; linarith only [key])
  · refine lt_of H.ck.D0 mr ?_
    have e : (b k i - d k * a) * y + (b k j - d k * c) * z = b k i * y + b k j * z - d k := by linear_combination -(d k) * ek
    rw [e]; simp only [D]
    linarith only [mul_pos H.ck.b0 y1, mul_pos H.ck.b1 z1]

/-! ### The lemma -/

/-- **The quadrilateral view through the hub.** The outline is the quadrilateral of the cap `p`, the corner `k`, the cap `q` and the hub. So, if `x` is not locally Rupert, then neither the hub nor `k` is higher than `p` or `q`. -/
theorem hub_quad (H : Tent x d b i j k p q r) (hN : ¬ IsLocallyRupert (univ.image x)) (C : Cell d b i j k a c) :
    0 ≤ ⟪x p - x 0, vw x i j k a c⟫ ∧ 0 ≤ ⟪x q - x 0, vw x i j k a c⟫ ∧ ⟪x k - x 0, vw x i j k a c⟫ ≤ ⟪x p - x 0, vw x i j k a c⟫ ∧
      ⟪x k - x 0, vw x i j k a c⟫ ≤ ⟪x q - x 0, vw x i j k a c⟫ := by
  have H' : Tent x d b j i k q p r := H.rot.swap
  have hO : HasOutline x (vw x i j k a c) ![p, k, q, 0] := by
    refine ⟨vw_ne H, fun l => ?_⟩
    have s1 := side_corner H' C.swap
    have s2 := side_hub H' C.swap
    rw [vw_swap] at s1 s2
    fin_cases l
    exacts [side_corner H C, s1.symm, s2.symm, side_hub H C]
  have hr : Function.Injective ![p, k, q, 0] := by
    have hn := H.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
  have low : (⟪x k - x 0, vw x i j k a c⟫ < ⟪x p - x 0, vw x i j k a c⟫ ∨ ⟪x k - x 0, vw x i j k a c⟫ < ⟪x q - x 0, vw x i j k a c⟫) ∨
      (0 < ⟪x p - x 0, vw x i j k a c⟫ ∨ 0 < ⟪x q - x 0, vw x i j k a c⟫) := by
    by_contra hn
    push Not at hn
    obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hn
    have V0 : 0 < ⟪vw x i j k a c, vw x i j k a c⟫ := real_inner_self_pos.2 (vw_ne H)
    have eV : ⟪x k - x 0, vw x i j k a c⟫ = a * ⟪x i - x 0, vw x i j k a c⟫ + c * ⟪x j - x 0, vw x i j k a c⟫ - ⟪vw x i j k a c, vw x i j k a c⟫ := by
      have e : ⟪vw x i j k a c, vw x i j k a c⟫ = a * ⟪x i - x 0, vw x i j k a c⟫ + c * ⟪x j - x 0, vw x i j k a c⟫ - ⟪x k - x 0, vw x i j k a c⟫ := by
        conv_lhs => arg 2; rw [vw]
        rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linarith only [e]
    have ep := H.ci.inner (vw x i j k a c)
    have eq := H.cj.inner (vw x i j k a c)
    have comm : ∀ t, ⟪vw x i j k a c, x t - x 0⟫ = ⟪x t - x 0, vw x i j k a c⟫ := fun _ => real_inner_comm _ _
    simp only [comm] at ep eq
    have e1 := mul_nonpos_of_nonneg_of_nonpos H.ci.D0.le n3
    have e2 := mul_nonpos_of_nonneg_of_nonpos H.ci.D0.le (sub_nonpos.2 n1)
    have e3 := mul_nonpos_of_nonneg_of_nonpos H.cj.D0.le n4
    have e4 := mul_nonpos_of_nonneg_of_nonpos H.cj.D0.le (sub_nonpos.2 n2)
    rw [mul_sub] at e2 e4
    rw [ep] at e1 e2
    rw [eq] at e3 e4
    simp only [D] at e2 e4
    exact hub_alg H.ci.d0 H.cj.d0 H.ci.b0 H.cj.b0 H.ci.b1.le H.cj.b1.le H.ij C.a0 C.c0 (C.sum H).le V0 eV
      (by linarith only [e1]) (by linarith only [e2]) (by linarith only [e3]) (by linarith only [e4])
  have L : ∀ s t, ⟪x s - x 0, vw x i j k a c⟫ < ⟪x t - x 0, vw x i j k a c⟫ → ⟪x s, vw x i j k a c⟫ < ⟪x t, vw x i j k a c⟫ := fun _ _ => inner_lt
  have L0 : ⟪x 0 - x 0, vw x i j k a c⟫ = 0 := by simp
  have T : ∀ t : Fin 4, ¬ ∀ l, l ≠ t → l ≠ t + 1 → ⟪x (![p, k, q, 0] l), vw x i j k a c⟫ < ⟪x (![p, k, q, 0] (l - 1)), vw x i j k a c⟫ ∨
      ⟪x (![p, k, q, 0] l), vw x i j k a c⟫ < ⟪x (![p, k, q, 0] (l + 1)), vw x i j k a c⟫ :=
    fun t ht => hN (LeverPentagon.locallyRupert_of_outline (k := 3) (by norm_num) hr hO t ht)
  by_contra hg
  have hg' : (⟪x p - x 0, vw x i j k a c⟫ < 0 ∨ ⟪x p - x 0, vw x i j k a c⟫ < ⟪x k - x 0, vw x i j k a c⟫) ∨
      (⟪x q - x 0, vw x i j k a c⟫ < ⟪x k - x 0, vw x i j k a c⟫ ∨ ⟪x q - x 0, vw x i j k a c⟫ < 0) := by
    by_contra hn; push Not at hn; exact hg ⟨hn.1.1, hn.2.2, hn.1.2, hn.2.1⟩
  rw [← L0] at hg' low
  replace hg' := hg'.imp (Or.imp (L _ _) (L _ _)) (Or.imp (L _ _) (L _ _))
  replace low := low.imp (Or.imp (L _ _) (L _ _)) (Or.imp (L _ _) (L _ _))
  rcases hg' with g | g <;> rcases low with l | l
  · refine T 2 fun t t1 t2 => ?_
    fin_cases t
    exacts [g, l, absurd rfl t1, absurd rfl t2]
  · refine T 1 fun t t1 t2 => ?_
    fin_cases t
    exacts [g, absurd rfl t1, absurd rfl t2, l.symm]
  · refine T 3 fun t t1 t2 => ?_
    fin_cases t
    exacts [absurd rfl t2, l, g, absurd rfl t1]
  · refine T 0 fun t t1 t2 => ?_
    fin_cases t
    exacts [absurd rfl t1, absurd rfl t2, g, l.symm]

/-- The same on the closure of the cell, if the cell is not empty. -/
theorem hub_quad_closed (H : Tent x d b i j k p q r) (hN : ¬ IsLocallyRupert (univ.image x)) {a₀ c₀ : ℝ} (C : Cell d b i j k a₀ c₀)
    (a0 : 0 ≤ a) (c0 : 0 ≤ c) (wi : a ≤ d i * (a + c - 1)) (wj : c ≤ d j * (a + c - 1)) (ni : b i k * a ≤ d i) (nj : b j k * c ≤ d j)
    (ki : d k * a ≤ b k i) (kj : d k * c ≤ b k j) :
    0 ≤ ⟪x p - x 0, vw x i j k a c⟫ ∧ 0 ≤ ⟪x q - x 0, vw x i j k a c⟫ ∧ ⟪x k - x 0, vw x i j k a c⟫ ≤ ⟪x p - x 0, vw x i j k a c⟫ ∧
      ⟪x k - x 0, vw x i j k a c⟫ ≤ ⟪x q - x 0, vw x i j k a c⟫ := by
  set w := fun t : ℝ => vw x i j k (a + t * (a₀ - a)) (c + t * (c₀ - c)) with hw
  have cw : Continuous w := by simp only [hw, vw]; fun_prop
  have w0 : w 0 = vw x i j k a c := by simp [hw]
  have mix : ∀ u u₀ v v₀ t : ℝ, 0 < t → t < 1 → u ≤ v → u₀ < v₀ → u + t * (u₀ - u) < v + t * (v₀ - v) := by
    intro u u₀ v v₀ t t0 t1 h h0
    nlinarith [mul_pos t0 (sub_pos.2 h0), mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 h)]
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), Cell d b i j k (a + t * (a₀ - a)) (c + t * (c₀ - c)) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    obtain ⟨t0, t1⟩ := ht
    have m := fun u u₀ v v₀ => mix u u₀ v v₀ t t0 t1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := m 0 0 a a₀ a0 C.a0; simpa using this
    · have := m 0 0 c c₀ c0 C.c0; simpa using this
    · have := m _ _ _ _ wi C.wi; linear_combination this
    · have := m _ _ _ _ wj C.wj; linear_combination this
    · have := m _ _ (d i) (d i) ni C.ni; linear_combination this
    · have := m _ _ (d j) (d j) nj C.nj; linear_combination this
    · have := m _ _ (b k i) (b k i) ki C.ki; linear_combination this
    · have := m _ _ (b k j) (b k j) kj C.kj; linear_combination this
  have A := lim0 (f := fun t => ⟪x p - x 0, w t⟫) (by fun_prop) (ev.mono fun _ h => (hub_quad H hN h).1)
  have B := lim0 (f := fun t => ⟪x q - x 0, w t⟫) (by fun_prop) (ev.mono fun _ h => (hub_quad H hN h).2.1)
  have E := lim0 (f := fun t => ⟪x p - x 0, w t⟫ - ⟪x k - x 0, w t⟫) (by fun_prop) (ev.mono fun _ h => sub_nonneg.2 (hub_quad H hN h).2.2.1)
  have F := lim0 (f := fun t => ⟪x q - x 0, w t⟫ - ⟪x k - x 0, w t⟫) (by fun_prop) (ev.mono fun _ h => sub_nonneg.2 (hub_quad H hN h).2.2.2)
  simp only [w0] at A B E F
  exact ⟨A, B, sub_nonneg.1 E, sub_nonneg.1 F⟩

/-- The cell is not empty for these numbers, and the hypotheses on the numbers can hold. -/
example : Cell (fun _ => 2) (fun _ _ => 11 / 5) 1 2 3 (7 / 8) (7 / 8) ∧ (2 : ℝ) * 2 < 11 / 5 * (11 / 5) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num

end Minimality.HubQuad

namespace Minimality.HubQuad

open Minimality.HubInFront Minimality.NextToAHubEdge

theorem _root_.MinimalityExtra.tricappedWithQuadViewThroughHubLocally :
    TricappedWithQuadViewThroughHubLocally := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 y z y0 z0 c1 c2 c3 c4 c5 c6 u h hh
  replace hS : Solid x := hS
  obtain ⟨d, b, H⟩ := tent_of_solid hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers H n1
  obtain ⟨rfl, rfl, rfl⟩ := numbers H.rot.swap n2
  obtain ⟨rfl, rfl, rfl⟩ := numbers H.rot n3
  by_contra hN
  obtain ⟨k1, k2, k3, k4⟩ := hub_quad H hN (a := y) (c := z) ⟨y0, z0, c1, c2, c3, c4, c5, c6⟩
  have e : ∀ i, ⟪x i - x 0, vw x 1 2 3 y z⟫ = h i - h 0 := fun i => by
    rw [real_inner_comm, inner_sub_right]; rfl
  simp only [e] at k1 k2 k3 k4
  rcases hh with g | g | g | g <;> linarith

end Minimality.HubQuad
