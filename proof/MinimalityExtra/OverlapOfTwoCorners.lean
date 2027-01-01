module

public import MinimalityExtra.TwoExtremeMetrics
public import MinimalityExtra.CappedOctahedron.Statements4

/-!
# The overlap of two directed corners for the type of the Septopert

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`,
with all ten faces. Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`,
with `q i l < 1` for `i ≠ l`. Two views at directed corners are used together.

- `affine_pos`, `box_pos`: an affine function which is positive at the corners is positive inside.
- `region`: a linear form in the products of the edges at the tip,
positive at eight points and not negative on two rays, is positive on the region cut out
  by the altitudes and a view through two piercing points.
- `altitude_bounds`: the two bounds from an altitude.
- `form`, `inner_form`: a product of two combinations of the edges at the tip.
- `overlapOfTwoCorners`: the theorem for two arbitrary directed corners.
- `overlapOfTwoDirectedCornersOneSign`: the two corners used with one wrong sign.
- an example.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.OverlapOfTwoCorners

open TipPiercing Below AcuteBase OneWrongSign

/-- An affine function which is positive at the two ends of an interval is positive inside. -/
theorem affine_pos {a s t T : ℝ} (h0 : 0 < a) (h1 : 0 < a + s * T) (t0 : 0 ≤ t) (tT : t ≤ T) : 0 < a
    + s * t := by
  rcases le_or_gt 0 s with h | h
  · exact add_pos_of_pos_of_nonneg h0 (mul_nonneg h t0)
  · linarith only [h1, mul_le_mul_of_nonpos_left tT h.le]

/-- The same for a rectangle. -/
theorem box_pos {a b c u v U V : ℝ} (h : ∀ y, y = 0 ∨ y = U → ∀ z, z = 0 ∨ z = V →
    0 < a + b * y + c * z) (u0 : 0 ≤ u) (uU : u ≤ U) (v0 : 0 ≤ v)
    (vV : v ≤ V) : 0 < a + b * u + c * v := by
  have side : ∀ z, z = 0 ∨ z = V → 0 < a + c * z + b * u := fun z hz => by
    have h0 := h 0 (.inl rfl) z hz
    have h1 := h U (.inr rfl) z hz
    exact affine_pos (by linarith only [h0]) (by linarith only [h1]) u0 uU
  have h0 := side 0 (.inl rfl)
  have h1 := side V (.inr rfl)
  have := affine_pos (a := a + b * u) (s := c) (T := V) (by linarith only [h0]) (by linarith only
      [h1]) v0 vV
  linarith only [this]

/-- The test of a form: not negative on two rays and positive at eight points. -/
def CornerTest (ρ κ μ Γ Δ : ℝ) (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  0 ≤ Φ 0 1 0 0 0 ∧ 0 ≤ Φ 0 1 0 0 Γ ∧ ∀ U, U = 0 ∨ U = Δ → ∀ V, V = 0 ∨ V = Γ → ∀ A,
      A = ρ + (ρ - μ) * U - κ * V →
    0 < Φ 1 (A / μ) U V 0 ∧ 0 < Φ 1 (A / (μ - κ * Γ)) U V (Γ * A / (μ - κ * Γ))

/-- **The region lemma.** A linear form which passes the test is positive on the region of the
products of the edges. -/
theorem region {Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {a b c d e : ℝ} (hΦ : ∀ L M u v w,
    Φ L M u v w = a * L + b * M + c * u + d * v + e * w)
    {ρ κ μ Γ Δ : ℝ} (κ0 : 0 ≤ κ) (shape1 : 0 < μ - κ * Γ) (shape2 : 0 < ρ + min 0 (ρ - μ) * Δ - κ *
        Γ) (test : CornerTest ρ κ μ Γ Δ Φ)
    {L M u v w : ℝ} (L0 : 0 < L) (u0 : 0 ≤ u) (uD : u ≤ Δ * L) (v0 : 0 ≤ v) (vG : v ≤ Γ * L) (w0 : 0
        ≤ w) (wG : w ≤ Γ * M)
    (pierce : ρ * L + (ρ - μ) * u + κ * (w - v) ≤ μ * M) : 0 < Φ L M u v w := by
  obtain ⟨M, rfl⟩ : ∃ z, M = L * z := ⟨M / L, by field_simp⟩
  obtain ⟨u, rfl⟩ : ∃ z, u = L * z := ⟨u / L, by field_simp⟩
  obtain ⟨v, rfl⟩ : ∃ z, v = L * z := ⟨v / L, by field_simp⟩
  obtain ⟨w, rfl⟩ : ∃ z, w = L * z := ⟨w / L, by field_simp⟩
  have u0 : 0 ≤ u := nonneg_of_mul_nonneg_right u0 L0
  have v0 : 0 ≤ v := nonneg_of_mul_nonneg_right v0 L0
  have w0 : 0 ≤ w := nonneg_of_mul_nonneg_right w0 L0
  have uD : u ≤ Δ := le_of_mul_le_mul_left (by linarith only [uD]) L0
  have vG : v ≤ Γ := le_of_mul_le_mul_left (by linarith only [vG]) L0
  have wG : w ≤ Γ * M := le_of_mul_le_mul_left (by linarith only [wG]) L0
  have pierce : ρ + (ρ - μ) * u + κ * (w - v) ≤ μ * M := le_of_mul_le_mul_left (by linarith only
      [pierce]) L0
  have e0 : Φ L (L * M) (L * u) (L * v) (L * w) = L * (a + b * M + c * u + d * v + e * w) :=
      by rw [hΦ]; ring
  rw [e0]
  refine mul_pos L0 ?_
  have Γ0 : 0 ≤ Γ := v0.trans vG
  have μ0 : 0 < μ := by linarith only [shape1, mul_nonneg κ0 Γ0]
  obtain ⟨A, hA⟩ : ∃ A, A = ρ + (ρ - μ) * u - κ * v := ⟨_, rfl⟩
  have A0 : 0 < A := by
    have h1 := mul_le_mul_of_nonpos_left uD (min_le_left 0 (ρ - μ))
    have h2 := mul_le_mul_of_nonneg_right (min_le_right 0 (ρ - μ)) u0
    have h3 := mul_le_mul_of_nonneg_left vG κ0
    linarith only [hA, shape2, h1, h2, h3]
  obtain ⟨b0, hb0⟩ : ∃ z, z = μ * M - κ * w := ⟨_, rfl⟩
  have Ab : A ≤ b0 := by linarith only [hA, hb0, pierce]
  have bp : 0 < b0 := A0.trans_le Ab
  have M0 : 0 ≤ M := by
    refine nonneg_of_mul_nonneg_right (a := μ) ?_ μ0
    linarith only [hb0, bp, mul_nonneg κ0 w0]
  obtain ⟨z, hz⟩ : ∃ z, z = A / b0 := ⟨_, rfl⟩
  have z0 : 0 ≤ z := hz ▸ (div_pos A0 bp).le
  have z1 : z ≤ 1 := by rw [hz, div_le_one bp]; exact Ab
  have zb : z * b0 = A := by rw [hz, div_mul_cancel₀ _ bp.ne']
  obtain ⟨r0, rG, pts⟩ := test
  have ray0 : 0 ≤ b := by rw [hΦ] at r0; linarith only [r0]
  have ray1 : 0 ≤ b + e * Γ := by rw [hΦ] at rG; linarith only [rG]
  have hom : 0 ≤ b * M + e * w := by
    rcases eq_or_lt_of_le Γ0 with h | h
    · rw [← h, zero_mul] at wG
      rw [le_antisymm wG w0, mul_zero, add_zero]; exact mul_nonneg ray0 M0
    · refine nonneg_of_mul_nonneg_right (a := Γ) ?_ h
      linarith only [mul_nonneg ray0 (sub_nonneg.2 wG), mul_nonneg ray1 w0]
  -- the two vertices
  have vert : ∀ s, (∀ y, y = 0 ∨ y = Δ → ∀ y', y' = 0 ∨ y' = Γ →
      0 < a + s * (ρ + (ρ - μ) * y - κ * y') + c * y + d * y') → 0 < a + s * A + c * u + d * v := by
    intro s h
    have := box_pos (a := a + s * ρ) (b := s * (ρ - μ) + c) (c := d - s * κ) (U := Δ) (V := Γ) (u :=
        u) (v := v)
      (fun y hy y' hy' => by linarith only [h y hy y' hy']) u0 uD v0 vG
    rw [hA]; linarith only [this]
  have V0 : 0 < a + b / μ * A + c * u + d * v := vert _ fun y hy y' hy' => by
    have h := (pts y hy y' hy' _ rfl).1
    rw [hΦ] at h
    refine h.trans_eq ?_
    ring
  have V1 : 0 < a + (b + e * Γ) / (μ - κ * Γ) * A + c * u + d * v := vert _ fun y hy y' hy' => by
    have h := (pts y hy y' hy' _ rfl).2
    rw [hΦ] at h
    refine h.trans_eq ?_
    ring
  -- the point on the plane of the piercing row
  have pl : μ * (z * M) - κ * (z * w) = A := by linear_combination zb - z * hb0
  have w'0 : 0 ≤ z * w := mul_nonneg z0 w0
  have w'G : z * w ≤ Γ * A / (μ - κ * Γ) := by
    rw [le_div_iff₀ shape1]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left wG z0) μ0.le
    have e1 : μ * (z * (Γ * M)) = Γ * A + Γ * κ * (z * w) := by linear_combination Γ * pl
    linarith only [h1, e1]
  have near : 0 < a + b * (z * M) + c * u + d * v + e * (z * w) := by
    have eM : z * M = (A + κ * (z * w)) / μ := by rw [eq_div_iff μ0.ne']; linear_combination pl
    have e1 : a + b * (z * M) + c * u + d * v + e * (z * w) = (a + b / μ * A + c * u + d * v) + (b *
        κ / μ + e) * (z * w) := by
      rw [eM]; ring
    rw [e1]
    refine affine_pos (T := Γ * A / (μ - κ * Γ)) V0 ?_ w'0 w'G
    have e2 : a + b / μ * A + c * u + d * v + (b * κ / μ + e) * (Γ * A / (μ - κ * Γ)) = a + (b + e *
        Γ) / (μ - κ * Γ) * A + c * u + d * v := by
      have h1 := μ0.ne'
      have h2 := shape1.ne'
      field_simp
      ring
    rw [e2]; exact V1
  linarith only [near, mul_nonneg (sub_nonneg.2 z1) hom]

example : (0 : ℝ) < 1 :=
  region (Φ := fun L _ _ _ _ => L) (a := 1) (b := 0) (c := 0) (d := 0) (e := 0) (fun _ _ _ _ _ =>
      by ring) (ρ := 1 / 4) (κ := 0) (μ := 1) (Γ := 0)
    (Δ := 0) le_rfl (by norm_num) (by norm_num) ⟨le_rfl, le_rfl, fun _ _ _ _ _ _ => ⟨one_pos,
        one_pos⟩⟩ (L := 1) (M := 1) (u := 0) (v := 0) (w := 0)
    one_pos le_rfl (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)

/-- **The two bounds from an altitude** in a face at the tip. -/
theorem altitude_bounds {c n Γ L M U V W : ℝ} (c0 : 0 < c) (L0 : 0 < L) (M0 : 0 < M) (U0 : 0 ≤ U)
    (V0 : 0 ≤ V) (W0 : 0 ≤ W) (D : 0 < L * M - U ^ 2)
    (A : 0 ≤ n * (L * M - U ^ 2) - c * ((M + U) * V + (L + U) * W)) (le : n ≤ Γ * c) : V ≤ Γ * L ∧
        W ≤ Γ * M := by
  have h : (M + U) * V + (L + U) * W ≤ Γ * (L * M - U ^ 2) := by
    refine le_of_mul_le_mul_left ?_ c0
    linarith only [A, mul_le_mul_of_nonneg_right le D.le]
  have v := mul_nonneg (add_nonneg M0.le U0) V0
  have w := mul_nonneg (add_nonneg L0.le U0) W0
  have Γ0 : 0 ≤ Γ := nonneg_of_mul_nonneg_left (b := L * M - U ^ 2) (by linarith only [h, v, w]) D
  constructor
  · refine le_of_mul_le_mul_right (a := M + U) ?_ (add_pos_of_pos_of_nonneg M0 U0)
    linarith only [h, w, mul_nonneg Γ0 (add_nonneg (mul_nonneg L0.le U0) (sq_nonneg U))]
  · refine le_of_mul_le_mul_right (a := L + U) ?_ (add_pos_of_pos_of_nonneg L0 U0)
    linarith only [h, v, mul_nonneg Γ0 (add_nonneg (mul_nonneg M0.le U0) (sq_nonneg U))]

example : (0 : ℝ) ≤ 1 * 1 ∧ (0 : ℝ) ≤ 1 * 1 :=
  altitude_bounds (c := 1) (n := 1) (U := 0) one_pos one_pos one_pos le_rfl le_rfl le_rfl (by
      norm_num) (by norm_num) (by norm_num)

/-- The product of the combinations `α` and `β` of the edges at the tip,
without the squared length of the edge `k`. -/
def form (α β : Fin 3 → ℝ) (i j k : Fin 3) (L M u v w : ℝ) : ℝ :=
  α i * β i * L + α j * β j * M - (α i * β j + α j * β i) * u - (α i * β k + α k * β i) * v - (α j *
      β k + α k * β j) * w

/-- The product of two combinations of three vectors, in the letters of their Gram matrix. -/
theorem inner_form (P : Fin 3 → ℝ³) (α β : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    ⟪∑ l, α l • P l, ∑ l, β l • P l⟫ = form α β i j k ⟪P i, P i⟫ ⟪P j, P j⟫ (-⟪P i, P j⟫) (-⟪P i,
        P k⟫) (-⟪P j, P k⟫) + α k * β k * ⟪P k, P k⟫ := by
  rw [sum_three' _ hij hjk hik, sum_three' _ hij hjk hik, form]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (P i) (P j), real_inner_comm (P i) (P k),
    real_inner_comm (P j) (P k)]
  ring

/-- **The overlap of two directed corners.** The corners are `x (3 + m) - x o` and `x (3 + m') - x
o'`, and the faces behind them see these directions from the
front. The numbers `Γ` and `Δ` are bounds from altitudes. For each choice of one comparison at each
corner, some positive combination has to pass the test, with
a coefficient of the squared length of `p k` which is not negative. -/
theorem overlapOfTwoCorners (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5},
        {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l,
        i ≠ l → q i l < 1)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (F N K : ℝ³)
    (hF : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) F) (hNn : IsOuterNormal x (![{0, 4,
        5}, {1, 3, 5}, {2, 3, 4}] j) N)
    (hK : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) K)
    (m o r : Fin 3) (hmo : m ≠ o) (hmr : m ≠ r) (hor : o ≠ r) (g : ℝ³) (hg : IsOuterNormal x (![{0,
        4, 5}, {1, 3, 5}, {2, 3, 4}] m) g)
    (guard : 0 < ⟪g, ![x 3, x 4, x 5] m - ![x 0, x 1, x 2] o⟫)
    (m' o' r' : Fin 3) (hmo' : m' ≠ o') (hmr' : m' ≠ r') (hor' : o' ≠ r') (g' : ℝ³) (hg' :
        IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] m') g')
    (guard' : 0 < ⟪g', ![x 3, x 4, x 5] m' - ![x 0, x 1, x 2] o'⟫)
    (Γ Δ ρ κ μ : ℝ)
    (hΓ : (0 ≤ ⟪N, ![x 0, x 1, x 2] i - x 6⟫ ∧ q i i + q i j - 1 ≤ Γ * q i k) ∨
      (0 ≤ ⟪F, ![x 0, x 1, x 2] j - x 6⟫ ∧ q j j + q j i - 1 ≤ Γ * q j k))
    (hΔ : (0 ≤ ⟪F, ![x 0, x 1, x 2] k - x 6⟫ ∧ q k k + q k i - 1 ≤ Δ * q k j) ∨
      (0 ≤ ⟪K, ![x 0, x 1, x 2] i - x 6⟫ ∧ q i i + q i k - 1 ≤ Δ * q i j))
    (hρ : ρ = q i i / (∑ l, q i l - 1)) (hκ : κ = q k k / (∑ l, q k l - 1)) (hμ : μ = 1 - ρ - κ)
    (shape1 : 0 < μ - κ * Γ) (shape2 : 0 < ρ + min 0 (ρ - μ) * Δ - κ * Γ)
    (A A' : Fin 2 → Fin 3 → ℝ) (hA : A = ![q r - Pi.single m 1,
        q m - q r]) (hA' : A' = ![q r' - Pi.single m' 1, q m' - q r'])
    (V V' : Fin 3 → ℝ) (hV : V = q m - Pi.single o 1) (hV' : V' = q m' - Pi.single o' 1)
    (comb : ∀ n n' : Fin 2, ∃ lam ν : ℝ, 0 < lam ∧ 0 < ν ∧ 0 ≤ lam * (A n k * V k) + ν * (A' n' k *
        V' k) ∧
      CornerTest ρ κ μ Γ Δ (fun L M u v w => lam * form (A n) V i j k L M u v w + ν * form (A' n')
          V' i j k L M u v w)) :
    IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have nine := nine_of_ten faces
  obtain ⟨tt, f, g0, H0⟩ := exists_solid nine hq
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ³, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have hp' : ∀ l, p l = ![x 0, x 1, x 2] l - x 6 := fun l => by rw [hp]
  -- the combinations of the edges
  have eq' : ∀ a, ∑ l, q a l • p l = ![x 3, x 4, x 5] a - x 6 := fun a => by simp only [hp', hq a]
  have one : ∀ a : Fin 3, ∑ l, (Pi.single a 1 : Fin 3 → ℝ) l • p l = p a := fun a => by
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
  have sub : ∀ y z : Fin 3 → ℝ, ∑ l, (y - z) l • p l = ∑ l, y l • p l - ∑ l, z l • p l := fun y z => by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  -- some comparison at each corner fails
  have fails : ∀ (m o r : Fin 3), m ≠ o → m ≠ r → o ≠ r → ∀ g : ℝ³, IsOuterNormal x (![{0, 4, 5},
      {1, 3, 5}, {2, 3, 4}] m) g →
      0 < ⟪g, ![x 3, x 4, x 5] m - ![x 0, x 1, x 2] o⟫ → ∀ (A : Fin 2 → Fin 3 → ℝ) (V : Fin 3 → ℝ),
      A = ![q r - Pi.single m 1, q m - q r] → V = q m - Pi.single o 1 → ∃ n, ⟪∑ l, A n l • p l, ∑ l,
          V l • p l⟫ ≤ 0 := by
    intro m o r hmo hmr hor g hg guard A V hA hV
    have eV : ∑ l, V l • p l = ![x 3, x 4, x 5] m - ![x 0, x 1, x 2] o := by
      rw [hV, sub, eq', one, hp']; abel
    have e0 : ∑ l, A 0 l • p l = (![x 3, x 4, x 5] r - x 6) - (![x 0, x 1, x 2] m - x 6) := by
      rw [show A 0 = q r - Pi.single m 1 by rw [hA]; rfl, sub, eq', one, hp']
    have e1 : ∑ l, A 1 l • p l = (![x 3, x 4, x 5] m - x 6) - (![x 3, x 4, x 5] r - x 6) := by
      rw [show A 1 = q m - q r by rw [hA]; rfl, sub, eq', eq']
    by_contra h
    simp only [not_exists, not_le] at h
    have h1 := h 0
    have h2 := h 1
    rw [e0, eV, inner_sub_left, sub_pos] at h1
    rw [e1, eV, inner_sub_left, sub_pos] at h2
    exact hN (locallyRupertForAViewAtADirectedCorner x q faces hq B m o r hmo hmr hor g hg _ rfl
        guard h1 h2)
  obtain ⟨n, hn⟩ := fails m o r hmo hmr hor g hg guard A V hA hV
  obtain ⟨n', hn'⟩ := fails m' o' r' hmo' hmr' hor' g' hg' guard' A' V' hA' hV'
  obtain ⟨lam, ν, lam0, ν0, Kc, test⟩ := comb n n'
  -- the Gram entries
  obtain ⟨L, hL⟩ : ∃ L, L = ⟪p i, p i⟫ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ⟪p j, p j⟫ := ⟨_, rfl⟩
  obtain ⟨KK, hKK⟩ : ∃ KK, KK = ⟪p k, p k⟫ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = -⟪p i, p j⟫ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = -⟪p i, p k⟫ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = -⟪p j, p k⟫ := ⟨_, rfl⟩
  have cji : ⟪p j, p i⟫ = -u := by rw [real_inner_comm, hu, neg_neg]
  have cki : ⟪p k, p i⟫ = -v := by rw [real_inner_comm, hv, neg_neg]
  have ckj : ⟪p k, p j⟫ = -w := by rw [real_inner_comm, hw, neg_neg]
  have cij : ⟪p i, p j⟫ = -u := by rw [hu, neg_neg]
  have cik : ⟪p i, p k⟫ = -v := by rw [hv, neg_neg]
  have cjk : ⟪p j, p k⟫ = -w := by rw [hw, neg_neg]
  have N0 := H0.nums
  -- the altitude for `Γ`
  have G : 0 < L ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ v ≤ Γ * L ∧ w ≤ Γ * M := by
    rcases hΓ with ⟨s, le⟩ | ⟨s, le⟩
    · have alt := row_altitude x q faces hq B hN i j k hij hjk hik p hp' N hNn (hp' i ▸ s) _ _ _ _ _
        rfl rfl rfl rfl rfl
      simp only [← hL, ← hM, cij, cik, cjk, neg_neg] at alt
      obtain ⟨alt, D, L0, M0, u0, v0, w0⟩ := alt
      obtain ⟨h1, h2⟩ := altitude_bounds (N0.pos i k) L0 M0 u0 v0 w0 D alt le
      exact ⟨L0, u0, v0, w0, h1, h2⟩
    · have alt := row_altitude x q faces hq B hN j i k hij.symm hik hjk p hp' F hF (hp' j ▸ s) _ _ _
        _ _ rfl rfl rfl rfl rfl
      simp only [← hL, ← hM, cji, cik, cjk, neg_neg] at alt
      obtain ⟨alt, D, M0, L0, u0, w0, v0⟩ := alt
      obtain ⟨h1, h2⟩ := altitude_bounds (N0.pos j k) M0 L0 u0 w0 v0 D alt le
      exact ⟨L0, u0, v0, w0, h2, h1⟩
  obtain ⟨L0, u0, v0, w0, vG, wG⟩ := G
  -- the altitude for `Δ`
  have uD : u ≤ Δ * L := by
    rcases hΔ with ⟨s, le⟩ | ⟨s, le⟩
    · have alt := row_altitude x q faces hq B hN k i j hik.symm hij hjk.symm p hp' F hF (hp' k ▸ s)
        _ _ _ _ _ rfl rfl rfl rfl rfl
      simp only [← hL, ← hKK, cki, ckj, cij, neg_neg] at alt
      obtain ⟨alt, D, K0, L1, v1, w1, u1⟩ := alt
      exact (altitude_bounds (N0.pos k j) K0 L1 v1 w1 u1 D alt le).2
    · have alt := row_altitude x q faces hq B hN i k j hik hjk.symm hij p hp' K hK (hp' i ▸ s) _ _ _
        _ _ rfl rfl rfl rfl rfl
      simp only [← hL, ← hKK, cik, cij, ckj, neg_neg] at alt
      obtain ⟨alt, D, L1, K0, v1, u1, w1⟩ := alt
      exact (altitude_bounds (N0.pos i j) L1 K0 v1 u1 w1 D alt le).1
  -- the view through two piercing points
  have pierce : ρ * L + (ρ - μ) * u + κ * (w - v) ≤ μ * M := by
    have h := viewThroughTwoPiercingPointsBelowOne x q (fun l => ∑ m,
        q l m - 1) (fun l => q l l / (∑ m, q l m - 1)) nine hq
      (fun _ => rfl) (fun _ => rfl) B hN i k j hik hjk.symm hij _ rfl
    simp only [← hp', ← hρ, ← hκ] at h
    simp only [inner_add_right, real_inner_smul_right, ← hL, ← hM, cij, cik, cjk, cji] at h
    rw [hμ]; linarith only [h]
  have κ0 : 0 ≤ κ := hκ ▸ (div_pos (N0.pos k k) (N0.height k)).le
  -- the combination
  have pos := region (Φ := fun L M u v w => lam * form (A n) V i j k L M u v w + ν * form (A' n') V'
      i j k L M u v w)
    (a := lam * (A n i * V i) + ν * (A' n' i * V' i)) (b := lam * (A n j * V j) + ν * (A' n' j * V'
        j))
    (c := -(lam * (A n i * V j + A n j * V i) + ν * (A' n' i * V' j + A' n' j * V' i)))
    (d := -(lam * (A n i * V k + A n k * V i) + ν * (A' n' i * V' k + A' n' k * V' i)))
    (e := -(lam * (A n j * V k + A n k * V j) + ν * (A' n' j * V' k + A' n' k * V' j)))
    (fun _ _ _ _ _ => by simp only [form]; ring) κ0 shape1 shape2 test L0 u0 uD v0 vG w0 wG pierce
  have E := inner_form p (A n) V hij hjk hik
  have E' := inner_form p (A' n') V' hij hjk hik
  simp only [← hL, ← hM, ← hKK, cij, cik, cjk, neg_neg] at E E'
  have h1 := mul_nonpos_of_nonneg_of_nonpos lam0.le (E ▸ hn)
  have h2 := mul_nonpos_of_nonneg_of_nonpos ν0.le (E' ▸ hn')
  have h3 := mul_nonneg Kc (hKK ▸ real_inner_self_nonneg : 0 ≤ KK)
  linarith only [pos, h1, h2, h3]

/-- **The overlap for one wrong sign.** -/
theorem _root_.MinimalityExtra.overlapOfTwoDirectedCornersOneSign :
    OverlapOfTwoDirectedCornersOneSign := by
  intro x q faces hq B i j k hij hjk hik F N K hF hNn hK Ki Fk a b c r d e l s t ha hb hc hr hd he
      hl hs ht ab tc te Γ Δ ρ κ μ hΓ hΔ hρ hκ hμ
    shape1 shape2 prod hprod X Y Z W J hX hY hZ hW hJ D E B' C hD hE hB hC Φ hΦ test
  obtain ⟨tt, f, g0, H0⟩ := exists_solid (nine_of_ten faces) hq
  have N0 := H0.nums
  have c0 : 0 < c := hc ▸ N0.pos i k
  have t0 : 0 < t := ht ▸ N0.pos k k
  have g00 : 0 < 1 - e := sub_pos.2 (he ▸ B j k hjk)
  have et : 0 < e - t := sub_pos.2 te
  have ct : 0 < c - t := sub_pos.2 tc
  have W0 : 0 < ⟪K, ![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i⟫ :=
    DirectedCorners.guard_of_signs x q faces hq k i j hik.symm hjk.symm hij (B k i hik.symm) (B j k
        hjk) K hK (.inl Ki)
  have J0 : 0 < ⟪F, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j⟫ :=
    DirectedCorners.guard_of_signs x q faces hq i j k hij hik hjk (B i j hij) (B k i hik.symm) F hF
        (.inr ⟨Fk, by rw [← ha, ← hb]; exact ab⟩)
  have sρ : ∑ m, q i m - 1 = a + b + c - 1 := by rw [sum_three' _ hij hjk hik, ha, hb, hc]
  have sκ : ∑ m, q k m - 1 = l + s + t - 1 := by rw [sum_three' _ hij hjk hik, hl, hs, ht]
  refine overlapOfTwoCorners x q faces hq B i j k hij hjk hik F N K hF hNn hK k i j hik.symm
      hjk.symm hij K hK W0 i j k hij hik hjk F hF J0
    Γ Δ ρ κ μ (by rwa [← ha, ← hb, ← hc, add_comm (q j j), ← hr, ← hd, ← he])
    (.inl ⟨Fk, by rwa [← ht, ← hl, ← hs]⟩) (by rw [sρ, ← ha]; exact hρ) 
    (by rw [sκ, ← ht]; exact hκ) hμ shape1 shape2
    _ _ rfl rfl _ _ rfl rfl (fun n n' => ?_)
  have key : ∀ (m : Fin 4) (lam ν : ℝ), 0 < lam → 0 < ν →
      (∀ L M u v w, Φ m L M u v w = lam * form (![q j - Pi.single k 1,
          q k - q j] n) (q k - Pi.single i 1) i j k L M u v w
        + ν * form (![q k - Pi.single i 1, q i - q k] n') (q i - Pi.single j 1) i j k L M u v w) →
      lam * (![q j - Pi.single k 1, q k - q j] n k * (q k - Pi.single i 1 : Fin 3 → ℝ) k)
        + ν * (![q k - Pi.single i 1, q i - q k] n' k * (q i - Pi.single j 1 : Fin 3 → ℝ) k) = 0 →
      ∃ lam ν : ℝ, 0 < lam ∧ 0 < ν ∧ 0 ≤ lam * (![q j - Pi.single k 1,
          q k - q j] n k * (q k - Pi.single i 1 : Fin 3 → ℝ) k)
          + ν * (![q k - Pi.single i 1, q i - q k] n' k * (q i - Pi.single j 1 : Fin 3 → ℝ) k) ∧
        CornerTest ρ κ μ Γ Δ (fun L M u v w => lam * form (![q j - Pi.single k 1,
            q k - q j] n) (q k - Pi.single i 1) i j k L M u v w
          + ν * form (![q k - Pi.single i 1, q i - q k] n') (q i - Pi.single j 1) i j k L M u v w)
              := by
    intro m lam ν lam0 ν0 eΦ eK
    refine ⟨lam, ν, lam0, ν0, eK.ge, ?_⟩
    have e1 : Φ m = fun L M u v w => lam * form (![q j - Pi.single k 1,
        q k - q j] n) (q k - Pi.single i 1) i j k L M u v w
        + ν * form (![q k - Pi.single i 1, q i - q k] n') (q i - Pi.single j 1) i j k L M u v w :=
            by
      funext L M u v w; exact eΦ L M u v w
    rw [← e1]; exact test m
  subst hΦ hD hE hB hC hprod hW hJ hX hY hZ
  subst ha hb hc hr hd he hl hs ht
  have hji := hij.symm
  have hkj := hjk.symm
  have hki := hik.symm
  fin_cases n <;> fin_cases n'
  · refine key 0 (q i k) (1 - q j k) c0 g00 (fun L M u v w => ?_) ?_
    all_goals simp [form, hij, hjk, hik, hji, hkj, hki]
    ring
  · refine key 2 (q i k * (q i k - q k k)) ((1 - q j k) * q k k) (mul_pos c0 ct) (mul_pos g00 t0)
      (fun L M u v w => ?_) ?_
    all_goals simp [form, hij, hjk, hik, hji, hkj, hki]
    ring
  · refine key 1 (q i k) (q j k - q k k) c0 et (fun L M u v w => ?_) ?_
    all_goals simp [form, hij, hjk, hik, hji, hkj, hki]
    ring
  · refine key 3 (q i k * (q i k - q k k)) ((q j k - q k k) * q k k) (mul_pos c0 ct) (mul_pos et t0)
      (fun L M u v w => ?_) ?_
    all_goals simp [form, hij, hjk, hik, hji, hkj, hki]
    ring

/-! ## An example

The coordinates below satisfy the conditions on the numbers. `TwoExtremeMetricsForOneWrongSign` does
not apply to them, since its first comparison has a
negative value at the first extreme metric. -/

set_option maxHeartbeats 1000000 in
-- thirty two exact evaluations
example : ∃ (a b c r d e l s t Γ Δ ρ κ μ : ℝ), a = 1 / 10 ∧ b = 4997 / 5000 ∧ c = 499 / 500 ∧
    r = 1 / 2 ∧ d = 13 / 20 ∧ e = 999 / 1000 ∧
    l = 497 / 500 ∧ s = 199 / 200 ∧ t = 1 / 100 ∧ 1 ≤ a + b ∧ t < c ∧ t < e ∧ a + b - 1 ≤ Γ * c ∧
        t + l - 1 ≤ Δ * s ∧
    ρ = a / (a + b + c - 1) ∧ κ = t / (l + s + t - 1) ∧ μ = 1 - ρ - κ ∧ 0 < μ - κ * Γ ∧
        0 < ρ + min 0 (ρ - μ) * Δ - κ * Γ ∧
    (∀ (prod : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ),
      (prod = fun y z L M u v w => y 0 * z 0 * L + y 1 * z 1 * M - (y 0 * z 1 + y 1 * z 0) * u - (y
          0 * z 2 + y 2 * z 0) * v
        - (y 1 * z 2 + y 2 * z 1) * w) →
      ∀ (X Y Z W J : Fin 3 → ℝ), X = ![a, b, c] → Y = ![r, d, e] → Z = ![l, s, t] → W = Z - ![1, 0,
          0] → J = X - ![0, 1, 0] →
      ∀ (D E B C : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ), D = prod (Y - ![0, 0, 1]) W → E = prod (Z - Y) W →
          B = prod (Z - ![1, 0, 0]) J → C = prod (X - Z) J →
      ∀ (Φ : Fin 4 → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ),
      (Φ = ![fun L M u v w => c * D L M u v w + (1 - e) * B L M u v w,
        fun L M u v w => c * E L M u v w + (e - t) * B L M u v w,
        fun L M u v w => c * (c - t) * D L M u v w + (1 - e) * t * C L M u v w,
        fun L M u v w => c * (c - t) * E L M u v w + (e - t) * t * C L M u v w]) →
      ∀ n, CornerTest ρ κ μ Γ Δ (Φ n)) ∧
    -- the first comparison of the test from two extreme metrics fails
    ∀ (s' t' n g m : ℝ), s' = d / (r + d + e - 1) → t' = κ → n = 1 - s' - t' → g = 1 - e →
        m = min ((a + b - 1) / c) ((r + d - 1) / e) →
      ∀ (P Q H : Fin 2 → ℝ), P = ![r + g * m, r] → Q = ![d * (n - t' * m) / s',
          (d + g * m) * n / (s' - t' * m)] →
      H = ![m * P 0 + g * (1 + m) * (n - t' * m) / t', m * Q 1 + g * (1 + m) * n / t'] →
      ¬ ∀ v, 0 < r * P v - (1 - d) * Q v - e * H v := by
  refine ⟨_, _, _, _, _, _, _, _, _, 497 / 4990, 4 / 995, 500 / 5487, 10 / 999, _, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl, by norm_num,
        by norm_num [min_def], ?_, ?_⟩
  · intro prod hprod X Y Z W J hX hY hZ hW hJ D E B C hD hE hB hC Φ hΦ n
    subst hΦ hD hE hB hC hprod hW hJ hX hY hZ
    fin_cases n <;> refine ⟨?_, ?_, fun U hU V hV A hA => ?_⟩
    all_goals try subst hA
    all_goals try rcases hU with rfl | rfl
    all_goals try rcases hV with rfl | rfl
    all_goals simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply]
    all_goals norm_num
  · intro s' t' n g m hs ht hn hg hm P Q H hP hQ hH h
    have h0 := h 0
    subst hH hP hQ hm hg hn hs ht
    norm_num [min_def] at h0

end MinimalityExtra.OverlapOfTwoCorners
