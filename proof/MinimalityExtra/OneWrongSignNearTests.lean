module

public import MinimalityExtra.OneWrongSignThreeTests
public import MinimalityExtra.OneWrongSignRows
public import MinimalityExtra.OneWrongSignCapSplit
public import MinimalityExtra.RowsOfAQuadrilateralView
public import MinimalityExtra.TwoCutsFromAnAltitude
public import MinimalityExtra.CappedOctahedron.Statements6

/-!
# One wrong sign for the type of the Septopert: tests with four rows

Letters as in `OneWrongSignThreeTests`: `P l = x l - x 6`, `Q a = x (3 + a) - x 6`, `n a b` is the product of the normal of the face with only `x a`
next to the tip with `P b`, and `c a = piercingNumber q a`.

* `testA` to `testF'`: a solid that satisfies the conditions of one test is locally Rupert. The weights solve three linear equations.
* `testA_explicit` to `testF_explicit'`: the same with the weights given by formulas.

Why: Each row is a quadratic form in the three edges at the tip that is nonnegative if the solid is not locally Rupert. The weights cancel the
squares of the edges, and what is left is negative, because no two edges at the tip make an acute angle.

The statements are in `MinimalityExtra/CappedOctahedron/Statements6.lean` and are proved at the end.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace OneWrongSignNearTests

open TipPiercing Below AcuteBase OneWrongSign TwoShears OneWrongSignTwoViews OneWrongSignShapeBound OneWrongSignFourRows

/-- Nonnegative rows with nonnegative weights cannot add up to a sum of tip products with positive coefficients, if one row with a positive
weight is positive when all tip products vanish. -/
theorem no_certificate {ι κ : Type*} [Fintype ι] [Fintype κ] (r m : ι → ℝ) (t e : κ → ℝ) (r0 : ∀ i, 0 ≤ r i) (m0 : ∀ i, 0 ≤ m i)
    (t0 : ∀ k, t k ≤ 0) (e0 : ∀ k, 0 < e k) (sum : ∑ i, m i * r i = ∑ k, e k * t k) (i₀ : ι) (mi : 0 < m i₀)
    (pos : (∀ k, t k = 0) → 0 < r i₀) : False := by
  have h1 : ∀ k ∈ Finset.univ, e k * t k ≤ 0 := fun k _ => mul_nonpos_of_nonneg_of_nonpos (e0 k).le (t0 k)
  have h2 : ∀ i ∈ Finset.univ, 0 ≤ m i * r i := fun i _ => mul_nonneg (m0 i) (r0 i)
  have z : ∑ k, e k * t k = 0 := le_antisymm (Finset.sum_nonpos h1) (sum ▸ Finset.sum_nonneg h2)
  have tz : ∀ k, t k = 0 := fun k =>
    (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos h1).1 z k (Finset.mem_univ k))).resolve_left (e0 k).ne'
  have := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (sum.trans z) i₀ (Finset.mem_univ i₀)
  exact (mul_pos mi (pos tz)).ne' this

/-- The hypotheses of `no_certificate`, except the impossible whole, can hold: one row `1` with the weight `1`. -/
example : ∃ (r m : Fin 1 → ℝ) (t e : Fin 1 → ℝ), (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ m i) ∧ (∀ k, t k ≤ 0) ∧ (∀ k, 0 < e k) ∧ 0 < m 0 ∧ 0 < r 0 :=
  ⟨1, 1, 0, 1, fun _ => zero_le_one, fun _ => zero_le_one, fun _ => le_rfl, fun _ => zero_lt_one, zero_lt_one, zero_lt_one⟩

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {G : Fin 3 → ℝ³} {i j k a b d : Fin 3}

/-! ## The rows -/

/-- The row of a quadrilateral view, `(P d - e P a) · (Q d - P b) ≥ 0`. -/
theorem rowQ (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hda : d ≠ a) (hab : a ≠ b) (hdb : d ≠ b) {e : ℝ} (e0 : 0 ≤ e)
    (na : 0 < ⟪G a, P x d⟫) (nb : 0 < ⟪G b, P x d⟫) (ea : e ≤ ⟪G a, P x d⟫) (eb : e * ⟪G b, P x a⟫ ≤ ⟪G b, P x d⟫) :
    0 ≤ ⟪P x d - e • P x a, Q x d - P x b⟫ := by
  have h := rowsOfAQuadrilateralViewWithAFreeNumber x q S.faces S.coord S.below hN d a b hda hab hdb G S.normal na nb e e0
    (by
      have o : ⟪G a, ![x 0, x 1, x 2] a - x 6⟫ = 1 := S.one a
      rw [o, mul_one]; exact ea) eb
  have e1 : ![x 3, x 4, x 5] d - ![x 0, x 1, x 2] b = Q x d - P x b := by unfold Q P; abel
  rw [e1] at h
  exact h

/-- The row of the view through two piercing points, `(P d - P a) · (c a P a + c b P b + (1 - c a - c b) P d) ≥ 0`. -/
theorem rowPV (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) :
    0 ≤ ⟪P x d - P x a, piercingNumber q a • P x a + piercingNumber q b • P x b + (1 - piercingNumber q a - piercingNumber q b) • P x d⟫ := by
  have h := pierce_row S.faces S.coord S.below hN (fun l => ∑ m, q l m - 1) (piercingNumber q) (fun _ => rfl) (fun _ => rfl) (P x)
    (fun _ => rfl) d b a hbd.symm hab.symm had.symm _ _ _ _ _ rfl rfl rfl rfl rfl
  simp only [inner_add_right, inner_sub_left, real_inner_smul_right, real_inner_comm (P x a) (P x d),
    real_inner_comm (P x b) (P x d), real_inner_comm (P x a) (P x b)] at h ⊢
  linear_combination h

/-- The row of an altitude, `(P b + s P a) · (P d + g P b) ≥ 0`, with the factor `g` of the first or of the second kind. -/
theorem rowR (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) {g : ℝ}
    (h : (0 ≤ ⟪G b, P x a⟫ ∧ q a a + q a b - 1 = g * q a d) ∨ (0 ≤ ⟪G a, P x b⟫ ∧ q b b + q b a - 1 = g * q b d)) :
    0 ≤ ⟪P x b + altitudeNumber q a d g • P x a, P x d + g • P x b⟫ := by
  obtain ⟨cpos, csum⟩ : (∀ l, 0 < piercingNumber q l) ∧ piercingNumber q a + piercingNumber q b + piercingNumber q d ≤ 1 :=
    piercing S hN hab hbd had
  have h1 : 0 < 1 - piercingNumber q a := by linarith only [csum, cpos b, cpos d]
  have h2 : 0 < 1 - piercingNumber q a - piercingNumber q d := by linarith only [csum, cpos b]
  have A : altitudeNumber q a d g * (1 - piercingNumber q a) ≤ piercingNumber q a ∨
      altitudeNumber q a d g * (1 - piercingNumber q a - piercingNumber q d) ≤ piercingNumber q a - piercingNumber q d * g := by
    unfold altitudeNumber
    rcases max_choice (piercingNumber q a / (1 - piercingNumber q a))
      ((piercingNumber q a - piercingNumber q d * g) / (1 - piercingNumber q a - piercingNumber q d)) with m | m <;> rw [m]
    · exact .inl (by rw [div_mul_cancel₀ _ h1.ne'])
    · exact .inr (by rw [div_mul_cancel₀ _ h2.ne'])
  have R := (twoCutsFromAltitudeBelowOne x q S.faces S.coord S.below hN a b d hab hbd had (P x) (fun _ => rfl)
    (piercingNumber q) (fun _ => rfl) (G a) (G b) (S.normal a) (S.normal b) g
    (h.imp (fun h => ⟨h.1, h.2.le⟩) (fun h => ⟨h.1, h.2.le⟩))
    (altitudeNumber q a d g) ((1 - piercingNumber q b) / piercingNumber q b) A
    (div_nonneg (by linarith only [csum, cpos a, cpos d]) (cpos b).le)
    (.inl (by rw [div_mul_cancel₀ _ (cpos b).ne']))).1
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at R ⊢
  linear_combination R

/-- The row of a pentagon with the factor `m`, `(Q b - P d) · (m P b - Q a) ≥ 0`. -/
theorem rowO (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) {m : ℝ}
    (C : PentagonRowConditions q a b d m) (F : 0 ≤ ⟪G b, Q x b - P x d⟫) : 0 ≤ ⟪Q x b - P x d, m • P x b - Q x a⟫ := by
  obtain ⟨m1, al, A⟩ := C
  have e : Q x b - P x d = ![x 3, x 4, x 5] b - ![x 0, x 1, x 2] d := by unfold Q P; abel
  rw [e] at F ⊢
  exact (pentagonFromABaseVertexToACapVertex x q S.faces S.coord a b d hab hbd had (S.below a b hab) (S.below b d hbd) (G b) (S.normal b) _ rfl F
    m m1 al A).resolve_right hN

/-- The same row with the factor `1`, whose condition is one inequality. -/
theorem rowO1 (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (C : q b d * (q a a + q a b - 1) ≤ q a d * (q b a + q b b - 1)) (F : 0 ≤ ⟪G b, Q x b - P x d⟫) : 0 ≤ ⟪Q x b - P x d, P x b - Q x a⟫ := by
  have e : Q x b - P x d = ![x 3, x 4, x 5] b - ![x 0, x 1, x 2] d := by unfold Q P; abel
  rw [e] at F ⊢
  exact (baseToCapPentagonNoFactor x q S.faces S.coord a b d hab hbd had (S.below a b hab) (S.below b d hbd) (G b)
    (S.normal b) _ rfl F C).resolve_right hN

/-- On the near side `h (P j) ≤ h (P k)`, where `h` is the normal of the cap, `(P i - Q k) · (Q i - P j) ≥ 0`. -/
theorem rowN (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (nij : ⟪G i, P x j⟫ ≤ 0) (nik : 0 < ⟪G i, P x k⟫) (nji : 0 < ⟪G j, P x i⟫) (njk : 0 < ⟪G j, P x k⟫) (nki : 0 < ⟪G k, P x i⟫)
    (nkj : 0 < ⟪G k, P x j⟫) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (near : ⟪h, P x j⟫ ≤ ⟪h, P x k⟫) :
    0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫ := by
  have H := product_nonpos_of_oneWrongSignBelowTheCap x q S.faces S.coord S.below k j i hjk.symm hij.symm hik.symm G S.normal h hh (P x)
    (fun _ => rfl) nkj nki njk nji nik nij (by rw [inner_sub_right]; exact sub_nonpos.2 near) hN
  change ⟪Q x k - P x i, Q x i - P x j⟫ ≤ 0 at H
  rw [← neg_sub (Q x k), inner_neg_left]
  exact neg_nonneg.2 H

/-! ## Four rows -/

/-- Four rows with the weights `1, m₁, m₂, m₃` whose sum is a positive combination of the tip products, the fourth one a row of an altitude. -/
theorem four_rows (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {r₀ r₁ r₂ m₁ m₂ m₃ s g eij eik ejk : ℝ} {u v w : Fin 3} (uv : u ≠ v) (vw : v ≠ w) (uw : u ≠ w)
    (h₀ : 0 ≤ r₀) (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h₃ : 0 ≤ ⟪P x u + s • P x v, P x w + g • P x u⟫) (g0 : 0 < g)
    (m10 : 0 ≤ m₁) (m20 : 0 ≤ m₂) (m30 : 0 < m₃) (pij : 0 < eij) (pik : 0 < eik) (pjk : 0 < ejk)
    (sum : r₀ + m₁ * r₁ + m₂ * r₂ + m₃ * ⟪P x u + s • P x v, P x w + g • P x u⟫
      = eij * ⟪P x i, P x j⟫ + eik * ⟪P x i, P x k⟫ + ejk * ⟪P x j, P x k⟫) : False := by
  refine no_certificate ![r₀, r₁, r₂, ⟪P x u + s • P x v, P x w + g • P x u⟫] ![1, m₁, m₂, m₃]
    ![⟪P x i, P x j⟫, ⟪P x i, P x k⟫, ⟪P x j, P x k⟫] ![eij, eik, ejk] ?_ ?_ ?_ ?_ ?_ 3 m30 ?_
  · intro l; fin_cases l <;> assumption
  · intro l; fin_cases l
    exacts [zero_le_one, m10, m20, m30.le]
  · intro l; fin_cases l
    exacts [S.acute hN i j hij, S.acute hN i k hik, S.acute hN j k hjk]
  · intro l; fin_cases l <;> assumption
  · simp only [Fin.sum_univ_four, Fin.sum_univ_three]
    change 1 * r₀ + m₁ * r₁ + m₂ * r₂ + m₃ * _ = eij * _ + eik * _ + ejk * _
    rw [one_mul]; exact sum
  · intro z
    have zij : ⟪P x i, P x j⟫ = 0 := z 0
    have zik : ⟪P x i, P x k⟫ = 0 := z 1
    have zjk : ⟪P x j, P x k⟫ = 0 := z 2
    have zero : ∀ a b : Fin 3, a ≠ b → ⟪P x a, P x b⟫ = 0 := by
      have all : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by clear z zij zik zjk sum h₃; omega
      intro a b h
      rcases all a with rfl | rfl | rfl <;> rcases all b with rfl | rfl | rfl <;>
        first
        | exact absurd rfl h
        | assumption
        | rwa [real_inner_comm]
    change 0 < ⟪P x u + s • P x v, P x w + g • P x u⟫
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, zero u w uw, zero v w vw,
      zero v u uv.symm, mul_zero, add_zero, zero_add]
    exact mul_pos g0 (real_inner_self_pos.2 (S.edge_ne u))

/-! ## The tests with weights as variables -/

/-- Two quadrilateral rows, an altitude row, and `t` times the product `(Q j - P k) · (P i - Q k)`. -/
theorem testA (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {c κ t g m₁ m₂ m₃ : ℝ}
    (c0 : 0 ≤ c)
    (κ0 : 0 ≤ κ)
    (g0 : 0 < g)
    (m10 : 0 ≤ m₁)
    (m20 : 0 ≤ m₂)
    (m30 : 0 < m₃)
    (nik : 0 < ⟪G i, P x k⟫)
    (njk : 0 < ⟪G j, P x k⟫)
    (nji : 0 < ⟪G j, P x i⟫)
    (nki : 0 < ⟪G k, P x i⟫)
    (cik : c ≤ ⟪G i, P x k⟫)
    (cjk : c * ⟪G j, P x i⟫ ≤ ⟪G j, P x k⟫)
    (κji : κ ≤ ⟪G j, P x i⟫)
    (κki : κ * ⟪G k, P x j⟫ ≤ ⟪G k, P x i⟫)
    (eg : q i i + q i k - 1 = g * q i j)
    (tW : 0 ≤ t * ⟪Q x j - P x k, P x i - Q x k⟫)
    (II : (1 - q k i) * q i i - m₁ * c * q k i + m₂ * q i i + t * (q j i * (1 - q k i)) = 0)
    (JJ : q k j * (1 - q i j) - m₂ * κ * q i j - t * (q j j * q k j) = 0)
    (KK : -(q k k * q i k) + m₁ * q k k + t * (q k k * (1 - q j k)) + m₃ * g = 0)
    (pij : 0 < -((1 - q k i) * (1 - q i j)) - q k j * q i i + m₁ * (c * (1 - q k j)) + m₂ * (q i j - κ * q i i) + m₃ * altitudeNumber q i j g + t * (q j j * (1 - q k i) - q j i * q k j))
    (pik : 0 < (1 - q k i) * q i k - q k k * q i i + m₁ * (q k i - c * q k k) - m₂ * (1 - q i k) + m₃ * (altitudeNumber q i j g * g) - t * (q j i * q k k + (1 - q j k) * (1 - q k i)))
    (pjk : 0 < q k k * (1 - q i j) - q k j * q i k - m₁ * (1 - q k j) + m₂ * (κ * (1 - q i k)) + m₃ + t * ((1 - q j k) * q k j - q j j * q k k))
    (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have r1 := rowQ S hN (d := k) (a := i) (b := j) hik.symm hij hjk.symm c0 nik njk cik cjk
  have r2 := rowQ S hN (d := i) (a := j) (b := k) hij hjk hik κ0 nji nki κji κki
  have r3 := rowR S hN (a := i) (b := k) (d := j) hik hjk.symm hij (g := g) (.inl ⟨nki.le, eg⟩)
  have eQ : ∀ a, Q x a = q a i • P x i + q a j • P x j + q a k • P x k := fun a => Q_expand S a hij hjk hik
  refine four_rows S hN hij hjk hik (u := k) (v := i) (w := j) (by tauto) (by tauto) (by tauto) (add_nonneg N0 tW) r1 r2 r3
    g0 m10 m20 m30 pij pik pjk ?_
  simp only [eQ, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)]
  linear_combination (norm := ring) ⟪P x i, P x i⟫ * II + ⟪P x j, P x j⟫ * JJ + ⟪P x k, P x k⟫ * KK

/-- Two rows of views through two piercing points and an altitude row. -/
theorem testB (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {g m₁ m₂ m₃ : ℝ}
    (g0 : 0 < g)
    (m10 : 0 ≤ m₁)
    (m20 : 0 ≤ m₂)
    (m30 : 0 < m₃)
    (nki : 0 ≤ ⟪G k, P x i⟫)
    (eg : q i i + q i k - 1 = g * q i j)
    (II : (1 - q k i) * q i i - m₁ * piercingNumber q i = 0)
    (JJ : q k j * (1 - q i j) - m₂ * piercingNumber q j = 0)
    (KK : -(q k k * q i k) + (m₁ + m₂) * (1 - piercingNumber q i - piercingNumber q j) + m₃ * g = 0)
    (pij : 0 < -((1 - q k i) * (1 - q i j)) - q k j * q i i - m₁ * piercingNumber q j - m₂ * piercingNumber q i + m₃ * altitudeNumber q i j g)
    (pik : 0 < (1 - q k i) * q i k - q k k * q i i + m₁ * (piercingNumber q i - (1 - piercingNumber q i - piercingNumber q j)) + m₂ * piercingNumber q i + m₃ * (altitudeNumber q i j g * g))
    (pjk : 0 < q k k * (1 - q i j) - q k j * q i k + m₁ * piercingNumber q j + m₂ * (piercingNumber q j - (1 - piercingNumber q i - piercingNumber q j)) + m₃)
    (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have r1 := rowPV S hN (a := i) (b := j) (d := k) hij hjk hik
  have r2 := rowPV S hN (a := j) (b := i) (d := k) hij.symm hik hjk
  have r3 := rowR S hN (a := i) (b := k) (d := j) hik hjk.symm hij (g := g) (.inl ⟨nki, eg⟩)
  have eQ : ∀ a, Q x a = q a i • P x i + q a j • P x j + q a k • P x k := fun a => Q_expand S a hij hjk hik
  refine four_rows S hN hij hjk hik (u := k) (v := i) (w := j) (by tauto) (by tauto) (by tauto) N0 r1 r2 r3
    g0 m10 m20 m30 pij pik pjk ?_
  simp only [eQ, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)]
  linear_combination (norm := ring) ⟪P x i, P x i⟫ * II + ⟪P x j, P x j⟫ * JJ + ⟪P x k, P x k⟫ * KK

/-- A quadrilateral row, a pentagon row with the factor `1` and an altitude row. -/
theorem testC (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {c g m₁ m₂ m₃ : ℝ}
    (c0 : 0 ≤ c)
    (g0 : 0 < g)
    (m10 : 0 ≤ m₁)
    (m20 : 0 ≤ m₂)
    (m30 : 0 < m₃)
    (nik : 0 < ⟪G i, P x k⟫)
    (njk : 0 < ⟪G j, P x k⟫)
    (cik : c ≤ ⟪G i, P x k⟫)
    (cjk : c * ⟪G j, P x i⟫ ≤ ⟪G j, P x k⟫)
    (nki : 0 ≤ ⟪G k, P x i⟫)
    (O : q k i * (q j j + q j k - 1) ≤ q j i * (q k j + q k k - 1))
    (F : 0 ≤ ⟪G k, Q x k - P x i⟫)
    (eg : q i i + q i k - 1 = g * q i j)
    (II : (1 - q k i) * q i i - m₁ * c * q k i + m₂ * ((1 - q k i) * q j i) + m₃ * g = 0)
    (JJ : q k j * (1 - q i j) - m₂ * (q k j * q j j) = 0)
    (KK : -(q k k * q i k) + m₁ * q k k + m₂ * (q k k * (1 - q j k)) = 0)
    (pij : 0 < -((1 - q k i) * (1 - q i j)) - q k j * q i i + m₁ * (c * (1 - q k j)) + m₂ * ((1 - q k i) * q j j - q k j * q j i) + m₃)
    (pik : 0 < (1 - q k i) * q i k - q k k * q i i + m₁ * (q k i - c * q k k) - m₂ * ((1 - q k i) * (1 - q j k) + q k k * q j i) + m₃ * (altitudeNumber q k j g * g))
    (pjk : 0 < q k k * (1 - q i j) - q k j * q i k - m₁ * (1 - q k j) + m₂ * (q k j * (1 - q j k) - q k k * q j j) + m₃ * altitudeNumber q k j g)
    (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have r1 := rowQ S hN (d := k) (a := i) (b := j) hik.symm hij hjk.symm c0 nik njk cik cjk
  have r2 := rowO1 S hN (a := j) (b := k) (d := i) hjk hik.symm hij.symm O F
  have r3 := rowR S hN (a := k) (b := i) (d := j) hik.symm hij hjk.symm (g := g) (.inr ⟨nki, eg⟩)
  have eQ : ∀ a, Q x a = q a i • P x i + q a j • P x j + q a k • P x k := fun a => Q_expand S a hij hjk hik
  refine four_rows S hN hij hjk hik (u := i) (v := k) (w := j) (by tauto) (by tauto) (by tauto) N0 r1 r2 r3
    g0 m10 m20 m30 pij pik pjk ?_
  simp only [eQ, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)]
  linear_combination (norm := ring) ⟪P x i, P x i⟫ * II + ⟪P x j, P x j⟫ * JJ + ⟪P x k, P x k⟫ * KK

/-- Two quadrilateral rows and the altitude row of the other side. -/
theorem testD (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {c κ g m₁ m₂ m₃ : ℝ}
    (c0 : 0 ≤ c)
    (κ0 : 0 ≤ κ)
    (g0 : 0 < g)
    (m10 : 0 ≤ m₁)
    (m20 : 0 ≤ m₂)
    (m30 : 0 < m₃)
    (nik : 0 < ⟪G i, P x k⟫)
    (njk : 0 < ⟪G j, P x k⟫)
    (nji : 0 < ⟪G j, P x i⟫)
    (nki : 0 < ⟪G k, P x i⟫)
    (cik : c ≤ ⟪G i, P x k⟫)
    (cjk : c * ⟪G j, P x i⟫ ≤ ⟪G j, P x k⟫)
    (κji : κ ≤ ⟪G j, P x i⟫)
    (κki : κ * ⟪G k, P x j⟫ ≤ ⟪G k, P x i⟫)
    (eg : q i i + q i j - 1 = g * q i k)
    (II : (1 - q k i) * q i i - m₁ * c * q k i + m₂ * q i i = 0)
    (JJ : q k j * (1 - q i j) - m₂ * κ * q i j + m₃ * g = 0)
    (KK : -(q k k * q i k) + m₁ * q k k = 0)
    (pij : 0 < -((1 - q k i) * (1 - q i j)) - q k j * q i i + m₁ * (c * (1 - q k j)) + m₂ * (q i j - κ * q i i) + m₃ * (altitudeNumber q i k g * g))
    (pik : 0 < (1 - q k i) * q i k - q k k * q i i + m₁ * (q k i - c * q k k) - m₂ * (1 - q i k) + m₃ * altitudeNumber q i k g)
    (pjk : 0 < q k k * (1 - q i j) - q k j * q i k - m₁ * (1 - q k j) + m₂ * (κ * (1 - q i k)) + m₃)
    (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have r1 := rowQ S hN (d := k) (a := i) (b := j) hik.symm hij hjk.symm c0 nik njk cik cjk
  have r2 := rowQ S hN (d := i) (a := j) (b := k) hij hjk hik κ0 nji nki κji κki
  have r3 := rowR S hN (a := i) (b := j) (d := k) hij hjk hik (g := g) (.inl ⟨nji.le, eg⟩)
  have eQ : ∀ a, Q x a = q a i • P x i + q a j • P x j + q a k • P x k := fun a => Q_expand S a hij hjk hik
  refine four_rows S hN hij hjk hik (u := j) (v := i) (w := k) (by tauto) (by tauto) (by tauto) N0 r1 r2 r3
    g0 m10 m20 m30 pij pik pjk ?_
  simp only [eQ, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)]
  linear_combination (norm := ring) ⟪P x i, P x i⟫ * II + ⟪P x j, P x j⟫ * JJ + ⟪P x k, P x k⟫ * KK

/-- A piercing row, a pentagon row with the factor `1` and an altitude row: `(Q i - P j) · (Q k - Q i)` is negative. -/
theorem testE (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {g m₁ m₂ m₃ : ℝ}
    (g0 : 0 < g)
    (m10 : 0 ≤ m₁)
    (m20 : 0 < m₂)
    (m30 : 0 ≤ m₃)
    (nji : 0 ≤ ⟪G j, P x i⟫)
    (O : q j k * (q i i + q i j - 1) ≤ q i k * (q j i + q j j - 1))
    (F : 0 ≤ ⟪G j, Q x j - P x k⟫)
    (eg : q i i + q i j - 1 = g * q i k)
    (II : q i i * (q k i - q i i) + m₂ * g - m₃ * (q i i * q j i) = 0)
    (JJ : -((1 - q i j) * (q k j - q i j)) - m₁ * piercingNumber q j + m₃ * (q j j * (1 - q i j)) = 0)
    (KK : q i k * (q k k - q i k) + m₁ * (1 - piercingNumber q j - piercingNumber q i) + m₃ * (q i k * (1 - q j k)) = 0)
    (pij : 0 < q i i * (q k j - q i j) - (1 - q i j) * (q k i - q i i) - m₁ * piercingNumber q i + m₂ * (altitudeNumber q j k g * g) + m₃ * (q j i * (1 - q i j) - q j j * q i i))
    (pik : 0 < q i i * (q k k - q i k) + q i k * (q k i - q i i) + m₁ * piercingNumber q i + m₂ + m₃ * (q i i * (1 - q j k) - q i k * q j i))
    (pjk : 0 < -((1 - q i j) * (q k k - q i k)) + q i k * (q k j - q i j) + m₁ * (piercingNumber q j - (1 - piercingNumber q j - piercingNumber q i)) + m₂ * altitudeNumber q j k g - m₃ * (q i k * q j j + (1 - q j k) * (1 - q i j)))
    (La : 0 ≤ ⟪Q x i - P x j, Q x k - Q x i⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have r1 := rowPV S hN (a := j) (b := i) (d := k) hij.symm hik hjk
  have r2 := rowO1 S hN (a := i) (b := j) (d := k) hij hjk hik O F
  have r3 := rowR S hN (a := j) (b := i) (d := k) hij.symm hik hjk (g := g) (.inr ⟨nji, eg⟩)
  have eQ : ∀ a, Q x a = q a i • P x i + q a j • P x j + q a k • P x k := fun a => Q_expand S a hij hjk hik
  refine four_rows S hN hij hjk hik (u := i) (v := j) (w := k) (by tauto) (by tauto) (by tauto) La r1 r2 r3
    g0 m10 m30 m20 pij pik pjk ?_
  simp only [eQ, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)]
  linear_combination (norm := ring) ⟪P x i, P x i⟫ * II + ⟪P x j, P x j⟫ * JJ + ⟪P x k, P x k⟫ * KK

/-- A piercing row, an altitude row and a pentagon row with the factor `μ`: `(Q i - P j) · (Q k - Q i)` is negative. -/
theorem testF (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {μ g m₁ m₂ m₃ : ℝ}
    (g0 : 0 < g)
    (m10 : 0 ≤ m₁)
    (m20 : 0 < m₂)
    (m30 : 0 ≤ m₃)
    (njk : 0 ≤ ⟪G j, P x k⟫)
    (O : PentagonRowConditions q j k i μ)
    (F : 0 ≤ ⟪G k, Q x k - P x i⟫)
    (eg : q k k + q k j - 1 = g * q k i)
    (II : q i i * (q k i - q i i) - m₁ * piercingNumber q i + m₃ * (q j i * (1 - q k i)) = 0)
    (JJ : -((1 - q i j) * (q k j - q i j)) + m₁ * (1 - piercingNumber q i - piercingNumber q k) + m₂ * g - m₃ * (q j j * q k j) = 0)
    (KK : q i k * (q k k - q i k) + m₃ * (q k k * (μ - q j k)) = 0)
    (pij : 0 < q i i * (q k j - q i j) - (1 - q i j) * (q k i - q i i) + m₁ * (piercingNumber q i - (1 - piercingNumber q i - piercingNumber q k)) + m₂ + m₃ * ((1 - q k i) * q j j - q k j * q j i))
    (pik : 0 < q i i * (q k k - q i k) + q i k * (q k i - q i i) - m₁ * piercingNumber q k + m₂ * altitudeNumber q k i g - m₃ * ((1 - q k i) * (μ - q j k) + q k k * q j i))
    (pjk : 0 < -((1 - q i j) * (q k k - q i k)) + q i k * (q k j - q i j) + m₁ * piercingNumber q k + m₂ * (altitudeNumber q k i g * g) + m₃ * (q k j * (μ - q j k) - q k k * q j j))
    (La : 0 ≤ ⟪Q x i - P x j, Q x k - Q x i⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have r1 := rowPV S hN (a := i) (b := k) (d := j) hik hjk.symm hij
  have r2 := rowO S hN (a := j) (b := k) (d := i) hjk hik.symm hij.symm O F
  have r3 := rowR S hN (a := k) (b := j) (d := i) hjk.symm hij.symm hik.symm (g := g) (.inl ⟨njk, eg⟩)
  have eQ : ∀ a, Q x a = q a i • P x i + q a j • P x j + q a k • P x k := fun a => Q_expand S a hij hjk hik
  refine four_rows S hN hij hjk hik (u := j) (v := k) (w := i) (by tauto) (by tauto) (by tauto) La r1 r2 r3
    g0 m10 m30 m20 pij pik pjk ?_
  simp only [eQ, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)]
  linear_combination (norm := ring) ⟪P x i, P x i⟫ * II + ⟪P x j, P x j⟫ * JJ + ⟪P x k, P x k⟫ * KK

/-- As `testF` with a quadrilateral row in place of the piercing row. -/
theorem testF' (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {c μ g m₁ m₂ m₃ : ℝ}
    (c0 : 0 ≤ c)
    (nik : 0 < ⟪G i, P x k⟫)
    (njk0 : 0 < ⟪G j, P x k⟫)
    (cik : c ≤ ⟪G i, P x k⟫)
    (cjk : c * ⟪G j, P x i⟫ ≤ ⟪G j, P x k⟫)
    (g0 : 0 < g)
    (m10 : 0 ≤ m₁)
    (m20 : 0 < m₂)
    (m30 : 0 ≤ m₃)
    (O : PentagonRowConditions q j k i μ)
    (F : 0 ≤ ⟪G k, Q x k - P x i⟫)
    (eg : q k k + q k j - 1 = g * q k i)
    (II : q i i * (q k i - q i i) - m₁ * c * q k i + m₃ * (q j i * (1 - q k i)) = 0)
    (JJ : -((1 - q i j) * (q k j - q i j)) + m₂ * g - m₃ * (q j j * q k j) = 0)
    (KK : q i k * (q k k - q i k) + m₁ * q k k + m₃ * (q k k * (μ - q j k)) = 0)
    (pij : 0 < q i i * (q k j - q i j) - (1 - q i j) * (q k i - q i i) + m₁ * (c * (1 - q k j)) + m₂ + m₃ * ((1 - q k i) * q j j - q k j * q j i))
    (pik : 0 < q i i * (q k k - q i k) + q i k * (q k i - q i i) + m₁ * (q k i - c * q k k) + m₂ * altitudeNumber q k i g - m₃ * ((1 - q k i) * (μ - q j k) + q k k * q j i))
    (pjk : 0 < -((1 - q i j) * (q k k - q i k)) + q i k * (q k j - q i j) - m₁ * (1 - q k j) + m₂ * (altitudeNumber q k i g * g) + m₃ * (q k j * (μ - q j k) - q k k * q j j))
    (La : 0 ≤ ⟪Q x i - P x j, Q x k - Q x i⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have r1 := rowQ S hN (d := k) (a := i) (b := j) hik.symm hij hjk.symm c0 nik njk0 cik cjk
  have r2 := rowO S hN (a := j) (b := k) (d := i) hjk hik.symm hij.symm O F
  have r3 := rowR S hN (a := k) (b := j) (d := i) hjk.symm hij.symm hik.symm (g := g) (.inl ⟨njk0.le, eg⟩)
  have eQ : ∀ a, Q x a = q a i • P x i + q a j • P x j + q a k • P x k := fun a => Q_expand S a hij hjk hik
  refine four_rows S hN hij hjk hik (u := j) (v := k) (w := i) (by tauto) (by tauto) (by tauto) La r1 r2 r3
    g0 m10 m30 m20 pij pik pjk ?_
  simp only [eQ, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)]
  linear_combination (norm := ring) ⟪P x i, P x i⟫ * II + ⟪P x j, P x j⟫ * JJ + ⟪P x k, P x k⟫ * KK

/-! ## The same tests with the weights given by formulas -/

/-- `testA` with the weights that solve the three equations of the squares. -/
theorem testA_explicit (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {c κ t g m₁ m₂ m₃ : ℝ}
    (g0 : 0 < g)
    (m10 : 0 ≤ m₁)
    (m20 : 0 ≤ m₂)
    (m30 : 0 < m₃)
    (nik : 0 < ⟪G i, P x k⟫)
    (njk : 0 < ⟪G j, P x k⟫)
    (nji : 0 < ⟪G j, P x i⟫)
    (nki : 0 < ⟪G k, P x i⟫)
    (cik : c ≤ ⟪G i, P x k⟫)
    (cjk : c * ⟪G j, P x i⟫ ≤ ⟪G j, P x k⟫)
    (κji : κ ≤ ⟪G j, P x i⟫)
    (κki : κ * ⟪G k, P x j⟫ ≤ ⟪G k, P x i⟫)
    (eg : q i i + q i k - 1 = g * q i j)
    (tW : 0 ≤ t * ⟪Q x j - P x k, P x i - Q x k⟫)
    (cp : 0 < c)
    (κp : 0 < κ)
    (e₂ : m₂ = q k j * (1 - q i j - t * q j j) / (κ * q i j))
    (e₁ : m₁ = (q i i * (1 - q k i + m₂) + t * (q j i * (1 - q k i))) / (c * q k i))
    (e₃ : m₃ = q k k * (q i k - m₁ - t * (1 - q j k)) / g)
    (pij : 0 < -((1 - q k i) * (1 - q i j)) - q k j * q i i + m₁ * (c * (1 - q k j)) + m₂ * (q i j - κ * q i i) + m₃ * altitudeNumber q i j g + t * (q j j * (1 - q k i) - q j i * q k j))
    (pik : 0 < (1 - q k i) * q i k - q k k * q i i + m₁ * (q k i - c * q k k) - m₂ * (1 - q i k) + m₃ * (altitudeNumber q i j g * g) - t * (q j i * q k k + (1 - q j k) * (1 - q k i)))
    (pjk : 0 < q k k * (1 - q i j) - q k j * q i k - m₁ * (1 - q k j) + m₂ * (κ * (1 - q i k)) + m₃ + t * ((1 - q j k) * q k j - q j j * q k k))
    (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have N := S.nums
  obtain ⟨cpos, csum⟩ : (∀ l, 0 < piercingNumber q l) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have g0' : g ≠ 0 := g0.ne'
  have : c ≠ 0 := cp.ne'
  have : κ ≠ 0 := κp.ne'
  have : q i j ≠ 0 := (N.pos i j).ne'
  have : q k i ≠ 0 := (N.pos k i).ne'
  refine hN (testA (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) S hij hjk hik cp.le κp.le g0 m10 m20 m30 nik njk nji nki cik cjk κji κki eg tW ?_ ?_ ?_ pij pik pjk N0)
  · subst m₃ m₁ m₂
    field_simp
    ring
  · subst m₃ m₁ m₂
    field_simp
    ring
  · subst m₃ m₁ m₂
    field_simp
    ring

/-- `testB` with the weights that solve the three equations of the squares. -/
theorem testB_explicit (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {g m₁ m₂ m₃ : ℝ}
    (g0 : 0 < g)
    (m10 : 0 ≤ m₁)
    (m20 : 0 ≤ m₂)
    (m30 : 0 < m₃)
    (nki : 0 ≤ ⟪G k, P x i⟫)
    (eg : q i i + q i k - 1 = g * q i j)
    (e₁ : m₁ = (1 - q k i) * q i i / piercingNumber q i)
    (e₂ : m₂ = q k j * (1 - q i j) / piercingNumber q j)
    (e₃ : m₃ = (q k k * q i k - (m₁ + m₂) * (1 - piercingNumber q i - piercingNumber q j)) / g)
    (pij : 0 < -((1 - q k i) * (1 - q i j)) - q k j * q i i - m₁ * piercingNumber q j - m₂ * piercingNumber q i + m₃ * altitudeNumber q i j g)
    (pik : 0 < (1 - q k i) * q i k - q k k * q i i + m₁ * (piercingNumber q i - (1 - piercingNumber q i - piercingNumber q j)) + m₂ * piercingNumber q i + m₃ * (altitudeNumber q i j g * g))
    (pjk : 0 < q k k * (1 - q i j) - q k j * q i k + m₁ * piercingNumber q j + m₂ * (piercingNumber q j - (1 - piercingNumber q i - piercingNumber q j)) + m₃)
    (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have N := S.nums
  obtain ⟨cpos, csum⟩ : (∀ l, 0 < piercingNumber q l) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have g0' : g ≠ 0 := g0.ne'
  have : piercingNumber q i ≠ 0 := (cpos i).ne'
  have : piercingNumber q j ≠ 0 := (cpos j).ne'
  refine hN (testB (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) S hij hjk hik g0 m10 m20 m30 nki eg ?_ ?_ ?_ pij pik pjk N0)
  · subst m₃ m₂ m₁
    field_simp
    ring
  · subst m₃ m₂ m₁
    field_simp
    ring
  · subst m₃ m₂ m₁
    field_simp
    ring

/-- `testC` with the weights that solve the three equations of the squares. -/
theorem testC_explicit (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {c g m₁ m₂ m₃ : ℝ}
    (c0 : 0 ≤ c)
    (g0 : 0 < g)
    (m10 : 0 ≤ m₁)
    (m20 : 0 ≤ m₂)
    (m30 : 0 < m₃)
    (nik : 0 < ⟪G i, P x k⟫)
    (njk : 0 < ⟪G j, P x k⟫)
    (cik : c ≤ ⟪G i, P x k⟫)
    (cjk : c * ⟪G j, P x i⟫ ≤ ⟪G j, P x k⟫)
    (nki : 0 ≤ ⟪G k, P x i⟫)
    (O : q k i * (q j j + q j k - 1) ≤ q j i * (q k j + q k k - 1))
    (F : 0 ≤ ⟪G k, Q x k - P x i⟫)
    (eg : q i i + q i k - 1 = g * q i j)
    (e₂ : m₂ = (1 - q i j) / q j j)
    (e₁ : m₁ = q i k - m₂ * (1 - q j k))
    (e₃ : m₃ = (c * q k i * m₁ - (1 - q k i) * (q i i + m₂ * q j i)) / g)
    (pij : 0 < -((1 - q k i) * (1 - q i j)) - q k j * q i i + m₁ * (c * (1 - q k j)) + m₂ * ((1 - q k i) * q j j - q k j * q j i) + m₃)
    (pik : 0 < (1 - q k i) * q i k - q k k * q i i + m₁ * (q k i - c * q k k) - m₂ * ((1 - q k i) * (1 - q j k) + q k k * q j i) + m₃ * (altitudeNumber q k j g * g))
    (pjk : 0 < q k k * (1 - q i j) - q k j * q i k - m₁ * (1 - q k j) + m₂ * (q k j * (1 - q j k) - q k k * q j j) + m₃ * altitudeNumber q k j g)
    (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have N := S.nums
  obtain ⟨cpos, csum⟩ : (∀ l, 0 < piercingNumber q l) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have g0' : g ≠ 0 := g0.ne'
  have : q j j ≠ 0 := (N.pos j j).ne'
  refine hN (testC (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) S hij hjk hik c0 g0 m10 m20 m30 nik njk cik cjk nki O F eg ?_ ?_ ?_ pij pik pjk N0)
  · subst m₃ m₁ m₂
    field_simp
    ring
  · subst m₃ m₁ m₂
    field_simp
    ring
  · subst m₃ m₁ m₂
    field_simp
    ring

/-- `testD` with the weights that solve the three equations of the squares. -/
theorem testD_explicit (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {c κ g m₁ m₂ m₃ : ℝ}
    (c0 : 0 ≤ c)
    (κ0 : 0 ≤ κ)
    (g0 : 0 < g)
    (m10 : 0 ≤ m₁)
    (m20 : 0 ≤ m₂)
    (m30 : 0 < m₃)
    (nik : 0 < ⟪G i, P x k⟫)
    (njk : 0 < ⟪G j, P x k⟫)
    (nji : 0 < ⟪G j, P x i⟫)
    (nki : 0 < ⟪G k, P x i⟫)
    (cik : c ≤ ⟪G i, P x k⟫)
    (cjk : c * ⟪G j, P x i⟫ ≤ ⟪G j, P x k⟫)
    (κji : κ ≤ ⟪G j, P x i⟫)
    (κki : κ * ⟪G k, P x j⟫ ≤ ⟪G k, P x i⟫)
    (eg : q i i + q i j - 1 = g * q i k)
    (e₁ : m₁ = q i k)
    (e₂ : m₂ = (c * q k i * q i k - (1 - q k i) * q i i) / q i i)
    (e₃ : m₃ = (m₂ * κ * q i j - q k j * (1 - q i j)) / g)
    (pij : 0 < -((1 - q k i) * (1 - q i j)) - q k j * q i i + m₁ * (c * (1 - q k j)) + m₂ * (q i j - κ * q i i) + m₃ * (altitudeNumber q i k g * g))
    (pik : 0 < (1 - q k i) * q i k - q k k * q i i + m₁ * (q k i - c * q k k) - m₂ * (1 - q i k) + m₃ * altitudeNumber q i k g)
    (pjk : 0 < q k k * (1 - q i j) - q k j * q i k - m₁ * (1 - q k j) + m₂ * (κ * (1 - q i k)) + m₃)
    (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have N := S.nums
  obtain ⟨cpos, csum⟩ : (∀ l, 0 < piercingNumber q l) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have g0' : g ≠ 0 := g0.ne'
  have : q i i ≠ 0 := (N.pos i i).ne'
  refine hN (testD (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) S hij hjk hik c0 κ0 g0 m10 m20 m30 nik njk nji nki cik cjk κji κki eg ?_ ?_ ?_ pij pik pjk N0)
  · subst m₃ m₂ m₁
    field_simp
    ring
  · subst m₃ m₂ m₁
    field_simp
    ring
  · subst m₃ m₂ m₁
    field_simp
    ring

/-- `testE` with the weights that solve the three equations of the squares. -/
theorem testE_explicit (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {g m₁ m₂ m₃ : ℝ}
    (g0 : 0 < g)
    (m10 : 0 ≤ m₁)
    (m20 : 0 < m₂)
    (m30 : 0 ≤ m₃)
    (nji : 0 ≤ ⟪G j, P x i⟫)
    (O : q j k * (q i i + q i j - 1) ≤ q i k * (q j i + q j j - 1))
    (F : 0 ≤ ⟪G j, Q x j - P x k⟫)
    (eg : q i i + q i j - 1 = g * q i k)
    (e₃ : m₃ = ((1 - piercingNumber q i - piercingNumber q j) * (1 - q i j) * (q k j - q i j) - piercingNumber q j * (q i k * (q k k - q i k))) / ((1 - piercingNumber q i - piercingNumber q j) * (1 - q i j) * q j j + piercingNumber q j * q i k * (1 - q j k)))
    (e₁ : m₁ = (1 - q i j) * (m₃ * q j j - (q k j - q i j)) / piercingNumber q j)
    (e₂ : m₂ = q i i * (m₃ * q j i - (q k i - q i i)) / g)
    (pij : 0 < q i i * (q k j - q i j) - (1 - q i j) * (q k i - q i i) - m₁ * piercingNumber q i + m₂ * (altitudeNumber q j k g * g) + m₃ * (q j i * (1 - q i j) - q j j * q i i))
    (pik : 0 < q i i * (q k k - q i k) + q i k * (q k i - q i i) + m₁ * piercingNumber q i + m₂ + m₃ * (q i i * (1 - q j k) - q i k * q j i))
    (pjk : 0 < -((1 - q i j) * (q k k - q i k)) + q i k * (q k j - q i j) + m₁ * (piercingNumber q j - (1 - piercingNumber q j - piercingNumber q i)) + m₂ * altitudeNumber q j k g - m₃ * (q i k * q j j + (1 - q j k) * (1 - q i j)))
    (La : 0 ≤ ⟪Q x i - P x j, Q x k - Q x i⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have N := S.nums
  obtain ⟨cpos, csum⟩ : (∀ l, 0 < piercingNumber q l) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have g0' : g ≠ 0 := g0.ne'
  have qx := S.below i j hij
  have qy := S.below j k hjk
  have qz := S.below k i hik.symm
  have dp : 0 < ((1 - piercingNumber q i - piercingNumber q j) * (1 - q i j) * q j j + piercingNumber q j * q i k * (1 - q j k)) :=
    add_pos (mul_pos (mul_pos (by linarith only [csum, cpos k]) (sub_pos.2 qx)) (N.pos j j)) (mul_pos (mul_pos (cpos j) (N.pos i k)) (sub_pos.2 qy))
  have h3 : m₃ * ((1 - piercingNumber q i - piercingNumber q j) * (1 - q i j) * q j j + piercingNumber q j * q i k * (1 - q j k)) = (1 - piercingNumber q i - piercingNumber q j) * (1 - q i j) * (q k j - q i j) - piercingNumber q j * (q i k * (q k k - q i k)) := by rw [e₃, div_mul_cancel₀ _ dp.ne']
  have h1 : m₁ * piercingNumber q j = (1 - q i j) * (m₃ * q j j - (q k j - q i j)) := by rw [e₁, div_mul_cancel₀ _ (cpos j).ne']
  have h2 : m₂ * g = q i i * (m₃ * q j i - (q k i - q i i)) := by rw [e₂, div_mul_cancel₀ _ g0']
  refine hN (testE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) S hij hjk hik g0 m10 m20 m30 nji O F eg ?_ ?_ ?_ pij pik pjk La)
  · linear_combination h2
  · linear_combination -h1
  · refine (mul_left_inj' (cpos j).ne').1 ?_
    rw [zero_mul]
    linear_combination (1 - piercingNumber q i - piercingNumber q j) * h1 + h3

/-- `testF` with the weights that solve the three equations of the squares. -/
theorem testF_explicit (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {μ g m₁ m₂ m₃ : ℝ}
    (g0 : 0 < g)
    (m10 : 0 ≤ m₁)
    (m20 : 0 < m₂)
    (m30 : 0 ≤ m₃)
    (njk : 0 ≤ ⟪G j, P x k⟫)
    (O : PentagonRowConditions q j k i μ)
    (F : 0 ≤ ⟪G k, Q x k - P x i⟫)
    (eg : q k k + q k j - 1 = g * q k i)
    (e₃ : m₃ = q i k * (q i k - q k k) / (q k k * (μ - q j k)))
    (e₁ : m₁ = (q i i * (q k i - q i i) + m₃ * (q j i * (1 - q k i))) / piercingNumber q i)
    (e₂ : m₂ = ((1 - q i j) * (q k j - q i j) + m₃ * (q j j * q k j) - m₁ * (1 - piercingNumber q i - piercingNumber q k)) / g)
    (pij : 0 < q i i * (q k j - q i j) - (1 - q i j) * (q k i - q i i) + m₁ * (piercingNumber q i - (1 - piercingNumber q i - piercingNumber q k)) + m₂ + m₃ * ((1 - q k i) * q j j - q k j * q j i))
    (pik : 0 < q i i * (q k k - q i k) + q i k * (q k i - q i i) - m₁ * piercingNumber q k + m₂ * altitudeNumber q k i g - m₃ * ((1 - q k i) * (μ - q j k) + q k k * q j i))
    (pjk : 0 < -((1 - q i j) * (q k k - q i k)) + q i k * (q k j - q i j) + m₁ * piercingNumber q k + m₂ * (altitudeNumber q k i g * g) + m₃ * (q k j * (μ - q j k) - q k k * q j j))
    (La : 0 ≤ ⟪Q x i - P x j, Q x k - Q x i⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have N := S.nums
  obtain ⟨cpos, csum⟩ : (∀ l, 0 < piercingNumber q l) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have g0' : g ≠ 0 := g0.ne'
  have qx := S.below i j hij
  have qy := S.below j k hjk
  have qz := S.below k i hik.symm
  have : piercingNumber q i ≠ 0 := (cpos i).ne'
  have : q k k ≠ 0 := (N.pos k k).ne'
  have : μ - q j k ≠ 0 := (sub_pos.2 (qy.trans_le O.1)).ne'
  refine hN (testF (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) S hij hjk hik g0 m10 m20 m30 njk O F eg ?_ ?_ ?_ pij pik pjk La)
  · subst m₂ m₁ m₃
    field_simp
    ring
  · subst m₂ m₁ m₃
    field_simp
    ring
  · subst m₂ m₁ m₃
    field_simp
    ring

/-- `testF'` with the weights that solve the three equations of the squares. -/
theorem testF_explicit' (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {c μ g m₁ m₂ m₃ : ℝ}
    (c0 : 0 ≤ c)
    (nik : 0 < ⟪G i, P x k⟫)
    (njk0 : 0 < ⟪G j, P x k⟫)
    (cik : c ≤ ⟪G i, P x k⟫)
    (cjk : c * ⟪G j, P x i⟫ ≤ ⟪G j, P x k⟫)
    (g0 : 0 < g)
    (m10 : 0 ≤ m₁)
    (m20 : 0 < m₂)
    (m30 : 0 ≤ m₃)
    (O : PentagonRowConditions q j k i μ)
    (F : 0 ≤ ⟪G k, Q x k - P x i⟫)
    (eg : q k k + q k j - 1 = g * q k i)
    (e₃ : m₃ = (c * q k i * (q i k * (q i k - q k k) / q k k) - q i i * (q k i - q i i)) / (c * q k i * (μ - q j k) + q j i * (1 - q k i)))
    (e₁ : m₁ = q i k * (q i k - q k k) / q k k - m₃ * (μ - q j k))
    (e₂ : m₂ = ((1 - q i j) * (q k j - q i j) + m₃ * (q j j * q k j)) / g)
    (pij : 0 < q i i * (q k j - q i j) - (1 - q i j) * (q k i - q i i) + m₁ * (c * (1 - q k j)) + m₂ + m₃ * ((1 - q k i) * q j j - q k j * q j i))
    (pik : 0 < q i i * (q k k - q i k) + q i k * (q k i - q i i) + m₁ * (q k i - c * q k k) + m₂ * altitudeNumber q k i g - m₃ * ((1 - q k i) * (μ - q j k) + q k k * q j i))
    (pjk : 0 < -((1 - q i j) * (q k k - q i k)) + q i k * (q k j - q i j) - m₁ * (1 - q k j) + m₂ * (altitudeNumber q k i g * g) + m₃ * (q k j * (μ - q j k) - q k k * q j j))
    (La : 0 ≤ ⟪Q x i - P x j, Q x k - Q x i⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have N := S.nums
  obtain ⟨cpos, csum⟩ : (∀ l, 0 < piercingNumber q l) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have g0' : g ≠ 0 := g0.ne'
  have qx := S.below i j hij
  have qy := S.below j k hjk
  have qz := S.below k i hik.symm
  have dp : 0 < (c * q k i * (μ - q j k) + q j i * (1 - q k i)) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg c0 (N.pos k i).le) (sub_nonneg.2 (qy.le.trans O.1))) (mul_pos (N.pos j i) (sub_pos.2 qz))
  have h3 : m₃ * (c * q k i * (μ - q j k) + q j i * (1 - q k i)) = c * q k i * (q i k * (q i k - q k k) / q k k) - q i i * (q k i - q i i) := by rw [e₃, div_mul_cancel₀ _ dp.ne']
  have hA : q i k * (q i k - q k k) / q k k * q k k = q i k * (q i k - q k k) := div_mul_cancel₀ _ (N.pos k k).ne'
  have h2 : m₂ * g = (1 - q i j) * (q k j - q i j) + m₃ * (q j j * q k j) := by rw [e₂, div_mul_cancel₀ _ g0']
  refine hN (testF' (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) S hij hjk hik c0 nik njk0 cik cjk g0 m10 m20 m30 O F eg ?_ ?_ ?_ pij pik pjk La)
  · linear_combination h3 - (c * q k i) * e₁
  · linear_combination h2
  · linear_combination q k k * e₁ + hA

/-! ## An example for `testA` -/

private noncomputable def exAq : Fin 3 → Fin 3 → ℝ := ![![13/100, 83/100, 93/100], ![17/50, 9/100, 99/100], ![49/50, 89/100, 13/100]]

private noncomputable def exAn : Fin 3 → Fin 3 → ℝ := ![![1, -110/1449, 976/1449], ![802/8945, 1, 1523/8945], ![4/541, 45/541, 1]]

private noncomputable def exA : Fin 7 → ℝ³ := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[13/100, 83/100, 93/100], !₂[17/50, 9/100, 99/100], !₂[49/50, 89/100, 13/100], !₂[0, 0, 0]]

private noncomputable def exAG : Fin 3 → ℝ³ := ![!₂[1, -110/1449, 976/1449], !₂[802/8945, 1, 1523/8945], !₂[4/541, 45/541, 1]]

set_option maxHeartbeats 2000000 in
-- seventy vertex-face comparisons
private theorem exA_normals : Normals exA exAq exAG where
  faces := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨!₂[-1, 0, 0], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [exA, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[0, -1, 0], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [exA, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[0, 0, -1], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [exA, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[-76/13, 1, 1], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [exA, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[1, -11/3, 1], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [exA, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[1, 1, -87/13], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [exA, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[1, -110/1449, 976/1449], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [exA, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[802/8945, 1, 1523/8945], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [exA, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[4/541, 45/541, 1], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [exA, PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[11768/17099, 4380/17099, 12832/17099], fun a ha b => ?_⟩
      fin_cases ha <;> fin_cases b <;> norm_num [exA, PiLp.inner_apply, Fin.sum_univ_three]
  coord a := by
    ext l
    fin_cases a <;> fin_cases l <;> norm_num [Q, P, exA, exAq, Fin.sum_univ_three]
  below a b h := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | norm_num [exAq]
  normal l := by
    intro a ha b
    fin_cases l <;> fin_cases ha <;> fin_cases b <;> norm_num [exA, exAG, PiLp.inner_apply, Fin.sum_univ_three]
  one l := by
    fin_cases l <;> norm_num [P, exA, exAG, PiLp.inner_apply, Fin.sum_univ_three]

private theorem exA_prod (a b : Fin 3) : ⟪exAG a, P exA b⟫ = exAn a b := by
  fin_cases a <;> fin_cases b <;> norm_num [P, exA, exAG, exAn, PiLp.inner_apply, Fin.sum_univ_three]

example : IsLocallyRupert (Finset.univ.image exA) := by
  have evP : ∀ a, piercingNumber exAq a = ![13/89, 3/14, 13/100] a := fun a => by
    fin_cases a <;> norm_num [piercingNumber, exAq, Fin.sum_univ_three]
  by_contra hN
  have hh : IsOuterNormal exA {3, 4, 5} !₂[11768/17099, 4380/17099, 12832/17099] := by
    intro a ha b
    fin_cases ha <;> fin_cases b <;> norm_num [exA, PiLp.inner_apply, Fin.sum_univ_three]
  have N := rowN (i := 0) (j := 1) (k := 2) exA_normals hN (by decide) (by decide) (by decide)
    (by rw [exA_prod]; norm_num [exAn]) (by rw [exA_prod]; norm_num [exAn]) (by rw [exA_prod]; norm_num [exAn])
    (by rw [exA_prod]; norm_num [exAn]) (by rw [exA_prod]; norm_num [exAn]) (by rw [exA_prod]; norm_num [exAn]) hh
    (by norm_num [P, exA, PiLp.inner_apply, Fin.sum_univ_three])
  refine hN (testA (x := exA) (q := exAq) (G := exAG) (i := 0) (j := 1) (k := 2) (c := 976/1449) (κ := 4/45) (t := 0) (g := 6/83) (m₁ := 185003559/453644800) (m₂ := 13617/6640) (m₃ := 205301291/218624000) exA_normals (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ N)
  all_goals (try simp only [altitudeNumber, evP, exA_prod])
  all_goals norm_num [exAq, exAn, P, Q, exA, exAG, PiLp.inner_apply, Fin.sum_univ_three]

end OneWrongSignNearTests

theorem twoQuadRowsProductAndAltitudeLocally : TwoQuadRowsProductAndAltitudeLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik
    c κ t g m₁ m₂ m₃ c0 κ0 g0 m10 m20 m30 nik njk nji nki cik cjk κji κki eg tW II JJ KK pij pik pjk N0
  exact OneWrongSignNearTests.testA ⟨hf, hc, hb, hn, h1⟩ hij hjk hik c0 κ0 g0 m10 m20 m30 nik njk nji nki cik cjk κji κki eg tW II JJ KK pij pik pjk N0

theorem twoPiercingRowsAndAnAltitudeLocally : TwoPiercingRowsAndAnAltitudeLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik
    g m₁ m₂ m₃ g0 m10 m20 m30 nki eg II JJ KK pij pik pjk N0
  exact OneWrongSignNearTests.testB ⟨hf, hc, hb, hn, h1⟩ hij hjk hik g0 m10 m20 m30 nki eg II JJ KK pij pik pjk N0

theorem quadPentagonAndAltitudeRowsLocally : QuadPentagonAndAltitudeRowsLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik
    c g m₁ m₂ m₃ c0 g0 m10 m20 m30 nik njk cik cjk nki O F eg II JJ KK pij pik pjk N0
  exact OneWrongSignNearTests.testC ⟨hf, hc, hb, hn, h1⟩ hij hjk hik c0 g0 m10 m20 m30 nik njk cik cjk nki O F eg II JJ KK pij pik pjk N0

theorem twoQuadRowsAndOtherAltitudeLocally : TwoQuadRowsAndOtherAltitudeLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik
    c κ g m₁ m₂ m₃ c0 κ0 g0 m10 m20 m30 nik njk nji nki cik cjk κji κki eg II JJ KK pij pik pjk N0
  exact OneWrongSignNearTests.testD ⟨hf, hc, hb, hn, h1⟩ hij hjk hik c0 κ0 g0 m10 m20 m30 nik njk nji nki cik cjk κji κki eg II JJ KK pij pik pjk N0

theorem piercingPentagonAndAltitudeLocally : PiercingPentagonAndAltitudeLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik
    g m₁ m₂ m₃ g0 m10 m20 m30 nji O F eg II JJ KK pij pik pjk La
  exact OneWrongSignNearTests.testE ⟨hf, hc, hb, hn, h1⟩ hij hjk hik g0 m10 m20 m30 nji O F eg II JJ KK pij pik pjk La

theorem piercingPentagonFactorAltitudeLocally : PiercingPentagonFactorAltitudeLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik
    μ g m₁ m₂ m₃ g0 m10 m20 m30 njk O F eg II JJ KK pij pik pjk La
  exact OneWrongSignNearTests.testF ⟨hf, hc, hb, hn, h1⟩ hij hjk hik g0 m10 m20 m30 njk O F eg II JJ KK pij pik pjk La

theorem quadPentagonFactorAltitudeLocally : QuadPentagonFactorAltitudeLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik
    c μ g m₁ m₂ m₃ c0 nik njk0 cik cjk g0 m10 m20 m30 O F eg II JJ KK pij pik pjk La
  exact OneWrongSignNearTests.testF' ⟨hf, hc, hb, hn, h1⟩ hij hjk hik c0 nik njk0 cik cjk g0 m10 m20 m30 O F eg II JJ KK pij pik pjk La

end MinimalityExtra
