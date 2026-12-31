module

public import MinimalityExtra.LargeEntryRowsToMinusASquare

/-!
# A tip and two triangles: one entry of at least one, two tests by the signed volume

The frame at the common point is that of `MinimalityExtra.LargeEntryRowsToMinusASquare`: `p l - P` are the vectors `I`, `J`, `K`, and the second triangle is `X = (0, a, b)`, `Y = (d, 0, e)`, `Z = (p, r, 0)`.
Here `a ≥ 1` and the five other entries are smaller than `1`.

- `algS`, `algP`, `algN`: the inequalities between the inner products.
- `Ctx`: the frame with the values of the ten normals; `exists_ctx`, `of_ctx`: every solid and numbering.
- `Ctx.rowIJXK`, `Ctx.rowIJKY`, `Ctx.rowK_J`, `Ctx.rowK_I`, `Ctx.rowSix`: the rows, on closed intervals of views.
- The statements `LocallyRupertForOneLargeEntry...` at the end, with examples.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.LargeEntryShapeTests

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.SixVertices MinimalityExtra.LargeEntryRowsToMinusASquare

/-! ## Algebra

Here `x`, `y`, `IJ`, `JJ` are the inner products `K·I`, `K·K`, `I·J`, `J·J` divided by `K·J`. -/

theorem algS {w κ σ x y IJ JJ : ℝ} (w1 : w < 1) (κ0 : 0 < κ) (σ0 : 0 < σ) (r1 : 0 ≤ IJ - w * x - σ * (JJ - w)) (rJK : 0 ≤ JJ - 1)
    (rS : 0 ≤ 1 - κ * IJ - w * y + w * κ * x) (rL : 0 ≤ w * y - 1) : False := by
  have hQ : 0 < JJ - w := by linarith
  have hP : 0 < IJ - w * x := by linarith [mul_pos σ0 hQ]
  linarith [mul_pos κ0 hP, show 0 ≤ (1 - w * y) - κ * (IJ - w * x) by linarith]

theorem algP {a b p r w l κ lam x y IJ JJ : ℝ} (b0 : 0 < b) (w0 : 0 < w) (l0 : 0 < l) (r0 : 0 < r) (p0 : 0 < p) (κ0 : 0 < κ) (lam0 : 0 ≤ lam)
    (hw : a * w = 1 - b) (hl : r * l = 1 - p)
    (rJI : 0 ≤ JJ - IJ) (rU : 0 ≤ 1 - w * y - lam * (JJ - w)) (rIZ : 0 ≤ (1 - p) * x - r) (rXZ : 0 ≤ -p * x + (a - r) + b * y)
    (r6 : 0 ≤ κ * IJ - w * κ * x - 1 + w * y) (rJK : 0 ≤ JJ - 1) (w1 : w < 1)
    (test : max 0 (1 - lam / κ) * ((l - w) / (b * l)) < lam * w * (1 / l - 1)) : False := by
  have hx : 1 / l ≤ x := by
    rw [div_le_iff₀ l0]
    have : 0 ≤ r * (x * l - 1) := by
      have e : r * (x * l - 1) = (1 - p) * x - r := by linear_combination x * hl
      rw [e]; exact rIZ
    linarith [nonneg_of_mul_nonneg_right this r0]
  have hQ : IJ - w * x + w * (x - 1) ≤ JJ - w := by linarith
  have hQ' : IJ - w * x + w * (1 / l - 1) ≤ JJ - w := by
    linarith [mul_le_mul_of_nonneg_left (show 1 / l - 1 ≤ x - 1 by linarith) w0.le]
  have h1 : lam * (IJ - w * x + w * (1 / l - 1)) ≤ 1 - w * y :=
    (mul_le_mul_of_nonneg_left hQ' lam0).trans (by linarith)
  have h2 : 1 - w * y ≤ κ * (IJ - w * x) := by linarith
  have h3 : lam / κ * (1 - w * y) ≤ lam * (IJ - w * x) := by
    have := mul_le_mul_of_nonneg_left h2 (div_nonneg lam0 κ0.le)
    have e : lam / κ * (κ * (IJ - w * x)) = lam * (IJ - w * x) := by field_simp
    linarith
  have h4 : lam * w * (1 / l - 1) ≤ (1 - lam / κ) * (1 - w * y) := by linarith
  have h5 : 1 - w * y ≤ (l - w) / (b * l) := by
    rw [le_div_iff₀ (mul_pos b0 l0)]
    have hpx : p / l ≤ p * x := by
      have := mul_le_mul_of_nonneg_left hx p0.le
      rwa [mul_one_div] at this
    have h6 : p ≤ l * (a - r + b * y) := by
      have := (div_le_iff₀ l0).1 (hpx.trans (show p * x ≤ a - r + b * y by linarith))
      linarith
    have h7 : w * p ≤ w * (l * (a - r + b * y)) := mul_le_mul_of_nonneg_left h6 w0.le
    have e : w * (l * (a - r + b * y)) - w * p = l - w - (1 - w * y) * (b * l) := by
      linear_combination l * hw - w * hl
    linarith
  have h0 : 0 < lam * w * (1 / l - 1) :=
    lt_of_le_of_lt (mul_nonneg (le_max_left _ _) (div_nonneg (by
      by_contra h
      have : 0 ≤ 1 - w * y := le_trans (mul_nonneg lam0 (by
        have := mul_nonneg w0.le (sub_nonneg.2 (show (1:ℝ) ≤ 1 / l by rw [le_div_iff₀ l0]; linarith))
        linarith [show 0 ≤ IJ - w * x by
          by_contra hh
          have : κ * (IJ - w * x) < 0 := mul_neg_of_pos_of_neg κ0 (not_le.1 hh)
          have q : 0 ≤ lam * (JJ - w) := mul_nonneg lam0 (by linarith)
          linarith])) h1
      have h8 : 1 - w * y < 0 := by
        by_contra hh
        have := (div_neg_of_neg_of_pos (show l - w < 0 by linarith) (mul_pos b0 l0))
        linarith
      linarith) (mul_pos b0 l0).le)) test
  have E0 : 0 ≤ 1 - w * y := by
    by_contra h
    have q : 0 ≤ lam * (JJ - w) := mul_nonneg lam0 (by linarith)
    linarith
  have h9 : (1 - lam / κ) * (1 - w * y) ≤ max 0 (1 - lam / κ) * ((l - w) / (b * l)) :=
    mul_le_mul (le_max_right _ _) h5 E0 (le_max_left _ _)
  linarith

theorem algN {a b p r w l κ ρ N' M A B C σ τ lam Pm x y IJ JJ : ℝ} (b0 : 0 < b) (w0 : 0 < w) (w1 : w < 1) (l0 : 0 < l) (l1 : l < 1) (r0 : 0 < r) (p0 : 0 < p)
    (κ0 : 0 < κ) (ρ0 : 0 ≤ ρ) (σ0 : 0 ≤ σ) (τ0 : 0 ≤ τ) (τw : τ ≤ w) (lam0 : 0 ≤ lam)
    (hw : a * w = 1 - b) (hl : r * l = 1 - p) (hN : N' = b / (p * w)) (hM : M = (1 / w - r) / p)
    (hA : A = τ / w + κ * (w - τ) * N') (hB : B = (w - τ) * (1 / w - κ * M)) (hC : C = 1 - σ * (1 + w * N' * ρ))
    (hPm : Pm = if 0 < C then max (σ * (1 - w)) (σ * w * (M - 1) / C) else σ * (1 - w))
    (rJK : 0 ≤ JJ - 1) (rJI : 0 ≤ JJ - IJ) (r1 : 0 ≤ IJ - w * x - σ * (JJ - w)) (r3 : 0 ≤ 1 - κ * IJ - τ * y + τ * κ * x)
    (r5 : 0 ≤ w * y - 1 - ρ * IJ + ρ * w * x) (rZI : 0 ≤ r - (1 - p) * x) (rZX : 0 ≤ p * x - (a - r) - b * y)
    (rZ : 0 ≤ -l * x + 1 + lam * l * IJ - lam * JJ)
    (test : C * Pm < σ * w * (M - 1) ∨ B < (κ + ρ * A) * Pm ∨ 1 < l * (M + N' * ρ * Pm) + lam * (1 - l) * max 1 (Pm + w * (M + N' * ρ * Pm))) :
    False := by
  obtain ⟨P, hP⟩ : ∃ P, P = IJ - w * x := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = w * y - 1 := ⟨_, rfl⟩
  have hy : y = (1 + L) / w := by rw [hL]; field_simp; ring
  have LP : ρ * P ≤ L := by rw [hP, hL]; linarith
  have xl : x ≤ 1 / l := by
    rw [le_div_iff₀ l0]
    have : 0 ≤ r * (1 - x * l) := by
      have e : r * (1 - x * l) = r - (1 - p) * x := by linear_combination -x * hl
      rw [e]; exact rZI
    linarith [nonneg_of_mul_nonneg_right this r0]
  have N0 : 0 ≤ N' := hN ▸ div_nonneg b0.le (mul_pos p0 w0).le
  have xM : M + N' * L ≤ x := by
    have e : p * (M + N' * L) = a - r + b * y := by
      rw [hM, hN, hy]; field_simp; linear_combination -hw
    exact le_of_mul_le_mul_left (show p * (M + N' * L) ≤ p * x by rw [e]; linarith) p0
  have Q1 : 1 - w ≤ JJ - w := by linarith
  have Q2 : P + w * (x - 1) ≤ JJ - w := by rw [hP]; linarith
  have PQ : σ * (JJ - w) ≤ P := by rw [hP]; linarith
  have P1 : σ * (1 - w) ≤ P := (mul_le_mul_of_nonneg_left Q1 σ0).trans PQ
  have P0 : 0 ≤ P := (mul_nonneg σ0 (by linarith)).trans P1
  have L0 : 0 ≤ L := (mul_nonneg ρ0 P0).trans LP
  have xM' : M + N' * ρ * P ≤ x := by
    have := mul_le_mul_of_nonneg_left LP N0
    linarith
  have CP : σ * w * (M - 1) ≤ C * P := by
    have h1 : σ * (P + w * (M + N' * ρ * P - 1)) ≤ P := by
      refine (mul_le_mul_of_nonneg_left ?_ σ0).trans PQ
      have := mul_le_mul_of_nonneg_left (show M + N' * ρ * P - 1 ≤ x - 1 by linarith) w0.le
      linarith
    rw [hC]; linarith
  have PmP : Pm ≤ P := by
    rw [hPm]; split_ifs with h
    · exact max_le P1 ((div_le_iff₀ h).2 (by linarith))
    · exact P1
  have Pm0 : σ * (1 - w) ≤ Pm := by
    rw [hPm]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have A0 : 0 ≤ A := hA ▸ add_nonneg (div_nonneg τ0 w0.le) (mul_nonneg (mul_nonneg κ0.le (by linarith)) N0)
  have k0 : 0 < κ + ρ * A := add_pos_of_pos_of_nonneg κ0 (mul_nonneg ρ0 A0)
  rcases test with test | test | test
  · rcases lt_or_ge 0 C with h | h
    · have : σ * w * (M - 1) / C ≤ Pm := by rw [hPm, ite_eq_left h]; exact le_max_right _ _
      rw [div_le_iff₀ h] at this
      linarith
    · have : C * P ≤ C * Pm := mul_le_mul_of_nonpos_left PmP h
      linarith
  · have h2 : κ * P + A * L ≤ B := by
      have h3 : κ * P + τ * L / w + κ * (w - τ) * x ≤ 1 - τ / w := by
        have e : κ * P + τ * L / w + κ * (w - τ) * x = 1 - τ / w - (1 - κ * IJ - τ * y + τ * κ * x) := by
          rw [hP, hy]; field_simp; ring
        linarith
      have h4 := mul_le_mul_of_nonneg_left xM (mul_nonneg κ0.le (sub_nonneg.2 τw))
      have e1 : A * L = τ * L / w + κ * (w - τ) * N' * L := by rw [hA]; ring
      have e2 : B = 1 - τ / w - κ * (w - τ) * M := by rw [hB]; field_simp
      linarith
    have h5 : (κ + ρ * A) * Pm ≤ (κ + ρ * A) * P := mul_le_mul_of_nonneg_left PmP k0.le
    have h6 := mul_le_mul_of_nonneg_left LP A0
    linarith
  · have h1 : M + N' * ρ * Pm ≤ x := by
      have := mul_le_mul_of_nonneg_left PmP (mul_nonneg N0 ρ0)
      linarith
    have h2 : max 1 (Pm + w * (M + N' * ρ * Pm)) ≤ max 1 IJ := by
      refine max_le_max le_rfl ?_
      have := mul_le_mul_of_nonneg_left h1 w0.le
      rw [hP] at PmP
      linarith
    have h3 : max 1 IJ ≤ JJ := max_le (by linarith) (by linarith)
    have h4 : (1 - l) * max 1 IJ ≤ JJ - l * IJ := by
      have := mul_le_mul_of_nonneg_left (le_max_right 1 IJ) l0.le
      linarith
    have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg lam0 (sub_nonneg.2 l1.le))
    have h6 := mul_le_mul_of_nonneg_left h4 lam0
    have h7 := mul_le_mul_of_nonneg_left h1 l0.le
    linarith

/-! ## The frame at the common point -/

/-- The solid in the frame at the common point of the three planes, with the values of the normals. The vertices are `I`, `J`, `K`, `X = (0, a, b)`, `Y = (d, 0, e)`, `Z = (p, r, 0)` and the tip `(c0, c1, c2)`. -/
structure Ctx (x : Fin 7 → ℝ³) (W : Fin 3 → ℝ³) (P0 : ℝ³) (q : Fin 3 → Fin 3 → ℝ) (T F G : Fin 3 → ℝ³) (m : ℝ³)
    (a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2 : ℝ) : Prop where
  frame : Frame x W P0 ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, a, b], ![d, 0, e], ![p, r, 0], ![c0, c1, c2]]
  solid : Solid x q T F G
  det : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)
  top : IsOuterNormal x {3, 4, 5} m
  ntop : ⟪m, x 3 - x 6⟫ = 1
  a1 : 1 ≤ a
  b0 : 0 < b
  d0 : 0 < d
  e0 : 0 < e
  p0 : 0 < p
  r0 : 0 < r
  b1' : b < 1
  d1 : d < 1
  e1 : e < 1
  p1 : p < 1
  r1 : r < 1
  s1 : 1 < d + e
  s2 : 1 < p + r
  c0p : 0 < c0
  c1p : 0 < c1
  c2p : 0 < c2
  Kp : 0 < K
  Kc : K * (1 - (c0 + c1 + c2)) = 1
  hw : a * w = 1 - b
  hl : r * l = 1 - p
  hk : e * κ = 1 - d
  hα : p * α = 1 - r
  hv : d * vv = 1 - e
  hτ : b * τ = a - 1
  a0p : 0 < a0
  b1p : 0 < b1
  l2p : 0 < l2
  m0p : 0 < m0
  m1p : 0 < m1
  m2p : 0 < m2
  mw : w * m2 < m1
  mr : m1 * (a * p + d * r - a * d) = m2 * (p * e + b * d - b * p)
  mden : 0 < p * e + b * d - b * p
  tv : ∀ y : Fin 3 → ℝ, ⟪T 0, comb3 W y⟫ = -(y 0 + c0 * (K * (y 0 + y 1 + y 2))) ∧ ⟪T 1, comb3 W y⟫ = -(y 1 + c1 * (K * (y 0 + y 1 + y 2)))
    ∧ ⟪T 2, comb3 W y⟫ = -(y 2 + c2 * (K * (y 0 + y 1 + y 2)))
  fv : ∀ y : Fin 3 → ℝ, ⟪F 0, comb3 W y⟫ = -(y 0 / c0) ∧ ⟪F 1, comb3 W y⟫ = -(y 1 / c1) ∧ ⟪F 2, comb3 W y⟫ = -(y 2 / c2)
  gv : ∀ y : Fin 3 → ℝ, ⟪G 0, comb3 W y⟫ = a0 * (y 0 + l * y 1 + κ * y 2) ∧ ⟪G 1, comb3 W y⟫ = b1 * (α * y 0 + y 1 - τ * y 2)
    ∧ ⟪G 2, comb3 W y⟫ = l2 * (vv * y 0 + w * y 1 + y 2)
  mv : ∀ y : Fin 3 → ℝ, ⟪m, comb3 W y⟫ = m0 * y 0 + m1 * y 1 + m2 * y 2

/-! ## The sides -/

theorem vis {N u v : ℝ³} {k X Y : ℝ} (hu : ⟪N, u⟫ = k * X) (hv : ⟪N, v⟫ = k * Y) (hk : 0 < k) (h0 : 0 ≤ X) (h1 : X = 0 → 0 < Y) :
    0 < ⟪N, u⟫ ∨ ⟪N, u⟫ = 0 ∧ 0 < ⟪N, v⟫ := by
  rcases h0.eq_or_lt with h | h
  · exact .inr ⟨by rw [hu, ← h, mul_zero], by rw [hv]; exact mul_pos hk (h1 h.symm)⟩
  · exact .inl (by rw [hu]; exact mul_pos hk h)

theorem hid {N u v : ℝ³} {k X Y : ℝ} (hu : ⟪N, u⟫ = k * X) (hv : ⟪N, v⟫ = k * Y) (hk : 0 < k) (h0 : X ≤ 0) (h1 : X = 0 → Y < 0) :
    ⟪N, u⟫ < 0 ∨ ⟪N, u⟫ = 0 ∧ ⟪N, v⟫ < 0 := by
  rcases h0.eq_or_lt with h | h
  · exact .inr ⟨by rw [hu, h, mul_zero], by rw [hv]; exact mul_neg_of_pos_of_neg hk (h1 h)⟩
  · exact .inl (by rw [hu]; exact mul_neg_of_pos_of_neg hk h)

section Rows

variable {x : Fin 7 → ℝ³} {W : Fin 3 → ℝ³} {P0 : ℝ³} {q : Fin 3 → Fin 3 → ℝ} {T F G : Fin 3 → ℝ³} {m : ℝ³}
    {a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2 : ℝ}

/-- A coordinate face that is visible along `u`. -/
theorem Ctx.fvis (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (i : Fin 3) {u v : Fin 3 → ℝ} (h0 : u i ≤ 0)
    (h1 : u i = 0 → v i < 0) : 0 < ⟪F i, comb3 W u⟫ ∨ ⟪F i, comb3 W u⟫ = 0 ∧ 0 < ⟪F i, comb3 W v⟫ := by
  have k : ∀ y : Fin 3 → ℝ, ⟪F i, comb3 W y⟫ = (![c0, c1, c2] i)⁻¹ * (-y i) := fun y => by
    fin_cases i <;> simp [C.fv y, div_eq_inv_mul]
  have cp : 0 < (![c0, c1, c2] i)⁻¹ := inv_pos.2 (by fin_cases i <;> simp [C.c0p, C.c1p, C.c2p])
  exact vis (k u) (k v) cp (by linarith) fun h => by linarith [h1 (by linarith)]

theorem Ctx.fhid (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (i : Fin 3) {u v : Fin 3 → ℝ} (h0 : 0 ≤ u i)
    (h1 : u i = 0 → 0 < v i) : ⟪F i, comb3 W u⟫ < 0 ∨ ⟪F i, comb3 W u⟫ = 0 ∧ ⟪F i, comb3 W v⟫ < 0 := by
  have k : ∀ y : Fin 3 → ℝ, ⟪F i, comb3 W y⟫ = (![c0, c1, c2] i)⁻¹ * (-y i) := fun y => by
    fin_cases i <;> simp [C.fv y, div_eq_inv_mul]
  have cp : 0 < (![c0, c1, c2] i)⁻¹ := inv_pos.2 (by fin_cases i <;> simp [C.c0p, C.c1p, C.c2p])
  exact hid (k u) (k v) cp (by linarith) fun h => by linarith [h1 (by linarith)]

theorem Ctx.tval (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (i : Fin 3) (y : Fin 3 → ℝ) :
    ⟪T i, comb3 W y⟫ = 1 * -(y i + ![c0, c1, c2] i * (K * (y 0 + y 1 + y 2))) := by
  rw [one_mul]; fin_cases i <;> simp [C.tv y]

/-- A face through the tip that is visible along `u`. -/
theorem Ctx.tvis (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (i : Fin 3) {u v : Fin 3 → ℝ}
    (h0 : u i + ![c0, c1, c2] i * (K * (u 0 + u 1 + u 2)) ≤ 0)
    (h1 : u i + ![c0, c1, c2] i * (K * (u 0 + u 1 + u 2)) = 0 → v i + ![c0, c1, c2] i * (K * (v 0 + v 1 + v 2)) < 0) :
    0 < ⟪T i, comb3 W u⟫ ∨ ⟪T i, comb3 W u⟫ = 0 ∧ 0 < ⟪T i, comb3 W v⟫ :=
  vis (C.tval i u) (C.tval i v) one_pos (by linarith) fun h => by linarith [h1 (by linarith)]

theorem Ctx.thid (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (i : Fin 3) {u v : Fin 3 → ℝ}
    (h0 : 0 ≤ u i + ![c0, c1, c2] i * (K * (u 0 + u 1 + u 2)))
    (h1 : u i + ![c0, c1, c2] i * (K * (u 0 + u 1 + u 2)) = 0 → 0 < v i + ![c0, c1, c2] i * (K * (v 0 + v 1 + v 2))) :
    ⟪T i, comb3 W u⟫ < 0 ∨ ⟪T i, comb3 W u⟫ = 0 ∧ ⟪T i, comb3 W v⟫ < 0 :=
  hid (C.tval i u) (C.tval i v) one_pos (by linarith) fun h => by linarith [h1 (by linarith)]

/-- The row of the outline `I`, `J`, `X`, `K` at the view `I - s J`. -/
theorem Ctx.rowIJXK (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    {s : ℝ} (s0 : 0 < s) (s1 : s < 1) (sc : s * (1 + c1 * K) ≤ c1 * K) (sα : s ≤ α) (sv : s * w ≤ vv)
    (y0 y1 y2 : ℝ) (t1 : 0 ≤ y0 + y1 - τ * y2) (t2 : 0 ≤ y0) (t3 : 0 ≤ y0 + w * y1 + y2) (t4 : 0 ≤ y0 + y1 + y2) :
    0 ≤ ⟪comb3 W ![1, -s, 0], comb3 W ![y0, y1, y2]⟫ := by
  have vv0 : 0 < vv := pos_of_mul_pos_right (C.hv ▸ sub_pos.2 C.e1) C.d0.le
  have w0 : 0 < w := pos_of_mul_pos_right (C.hw ▸ sub_pos.2 C.b1') (zero_le_one.trans C.a1)
  have α0 : 0 < α := pos_of_mul_pos_right (C.hα ▸ sub_pos.2 C.r1) C.p0.le
  have τ0 : 0 ≤ τ := nonneg_of_mul_nonneg_right (C.hτ ▸ sub_nonneg.2 C.a1) C.b0
  obtain ⟨M, hM⟩ : ∃ M, M = 1 / vv + 1 := ⟨_, rfl⟩
  have M0 : 0 < M := hM ▸ add_pos (div_pos one_pos vv0) one_pos
  have Mv : vv * M = 1 + vv := by rw [hM]; field_simp
  have cK : 0 < c1 * K := mul_pos C.c1p C.Kp
  obtain ⟨s01, s13, s32, s20, -, -, -, -⟩ := C.solid.sides C.det (comb3 W ![1, -s, 0]) (comb3 W ![M, 1, -1])
  have h01 : Side x (comb3 W ![1, -s, 0]) (comb3 W ![M, 1, -1]) 0 1 := by
    refine s01 (C.fvis 2 (by simp) (by simp)) (C.thid 2 ?_ ?_)
    · simp; exact mul_nonneg C.c2p.le (mul_nonneg C.Kp.le (by linarith))
    · simp; intro h
      rcases h with h | h | h <;> linarith [C.c2p, C.Kp]
  have h13 : Side x (comb3 W ![1, -s, 0]) (comb3 W ![M, 1, -1]) 1 3 := by
    refine s13 (vis (C.gv _).2.1 (C.gv _).2.1 C.b1p ?_ ?_) (C.fhid 0 (by simp) (by simp))
    · simp; linarith
    · simp; intro _; linarith [mul_pos α0 M0]
  have h32 : Side x (comb3 W ![1, -s, 0]) (comb3 W ![M, 1, -1]) 3 2 := by
    refine s32 (vis (C.gv _).2.2 (C.gv _).2.2 C.l2p ?_ ?_) (C.fhid 0 (by simp) (by simp))
    · simp; linarith
    · simp; intro _; linarith
  have h20 : Side x (comb3 W ![1, -s, 0]) (comb3 W ![M, 1, -1]) 2 0 := by
    refine s20 (C.fvis 1 (by simp [s0.le]) (by simp [s0.ne'])) (C.thid 1 ?_ ?_)
    · simp; linarith
    · simp; intro _; linarith [mul_pos cK M0]
  refine row4 (v := comb3 W ![M, 1, -1]) (by decide) h01 h13 h32 h20 ?_ ?_ ?_ ?_ hN
  all_goals refine C.frame.turn _ _ _ _ ?_
  all_goals simp
  · have h := mul_nonneg C.b0.le t1
    have e : b * (τ * y2) = (a - 1) * y2 := by rw [← C.hτ]; ring
    linarith
  · have h := mul_nonneg (show 0 ≤ a + b - 1 by linarith [C.a1, C.b0]) t2
    linarith
  · have h := mul_nonneg (zero_le_one.trans C.a1) t3
    have e : a * (w * y1) = (1 - b) * y1 := by rw [← C.hw]; ring
    linarith
  · linarith

/-- The row of the outline `I`, `J`, `K`, `Y` at the view `J - s K`. -/
theorem Ctx.rowIJKY (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    {s : ℝ} (s0 : 0 ≤ s) (sw : s ≤ w) (sc : s * (1 + c2 * K) ≤ c2 * K) (sl : s * κ ≤ l)
    (y0 y1 y2 : ℝ) (t1 : 0 ≤ y0 + y1 + y2) (t2 : 0 ≤ vv * y0 + y1 + y2) (t3 : 0 ≤ y1) (t4 : 0 ≤ y0 + y1 + κ * y2) :
    0 ≤ ⟪comb3 W ![0, 1, -s], comb3 W ![y0, y1, y2]⟫ := by
  have vv0 : 0 < vv := pos_of_mul_pos_right (C.hv ▸ sub_pos.2 C.e1) C.d0.le
  have w0 : 0 < w := pos_of_mul_pos_right (C.hw ▸ sub_pos.2 C.b1') (zero_le_one.trans C.a1)
  have w1 : w < 1 := by
    have : a * w < a * 1 := by rw [C.hw, mul_one]; linarith [C.b0, C.a1]
    exact lt_of_mul_lt_mul_left this (zero_le_one.trans C.a1)
  have l0 : 0 < l := pos_of_mul_pos_right (C.hl ▸ sub_pos.2 C.p1) C.r0.le
  have κ0 : 0 < κ := pos_of_mul_pos_right (C.hk ▸ sub_pos.2 C.d1) C.e0.le
  have cK : 0 < c2 * K := mul_pos C.c2p C.Kp
  obtain ⟨M, hM⟩ : ∃ M, M = 2 + 1 / (c2 * K) + (vv + 2) / w + (κ + 2) / l := ⟨_, rfl⟩
  have i1 : 0 < 1 / (c2 * K) := div_pos one_pos cK
  have i2 : 0 < (vv + 2) / w := div_pos (by linarith) w0
  have i3 : 0 < (κ + 2) / l := div_pos (by linarith) l0
  have m1 : 1 < c2 * K * (M - 2) := by
    have : c2 * K * (1 / (c2 * K)) = 1 := mul_one_div_cancel cK.ne'
    have h := mul_lt_mul_of_pos_left (show 1 / (c2 * K) < M - 2 by linarith) cK
    linarith
  have m2 : vv + 1 < w * M := by
    have : w * ((vv + 2) / w) = vv + 2 := by field_simp
    have h := mul_le_mul_of_nonneg_left (show (vv + 2) / w ≤ M by linarith) w0.le
    linarith
  have m3 : κ + 1 < l * M := by
    have : l * ((κ + 2) / l) = κ + 2 := by field_simp
    have h := mul_le_mul_of_nonneg_left (show (κ + 2) / l ≤ M by linarith) l0.le
    linarith
  obtain ⟨s01, -, -, -, s24, s40, -, -⟩ := C.solid.sides C.det (comb3 W ![0, 1, -s]) (comb3 W ![-1, M, -1])
  obtain ⟨s12, -, -, -⟩ := C.solid.sides' C.det (comb3 W ![0, 1, -s]) (comb3 W ![-1, M, -1])
  have s1 : s < 1 := sw.trans_lt w1
  have h01 : Side x (comb3 W ![0, 1, -s]) (comb3 W ![-1, M, -1]) 0 1 := by
    refine s01 (C.fvis 2 (by simp [s0]) (by simp)) (C.thid 2 ?_ ?_)
    · simp; linarith
    · simp; intro _
      linarith
  have h12 : Side x (comb3 W ![0, 1, -s]) (comb3 W ![-1, M, -1]) 1 2 := by
    refine s12 (C.fvis 0 (by simp) (by simp)) (C.thid 0 ?_ ?_)
    · simp; exact mul_nonneg C.c0p.le (mul_nonneg C.Kp.le (by linarith))
    · simp; intro h
      rcases h with h | h | h <;> linarith [C.c0p, C.Kp]
  have h24 : Side x (comb3 W ![0, 1, -s]) (comb3 W ![-1, M, -1]) 2 4 := by
    refine s24 (vis (C.gv _).2.2 (C.gv _).2.2 C.l2p ?_ ?_) (C.fhid 1 (by simp) (by simp))
    · simp; linarith
    · simp; intro _; linarith
  have h40 : Side x (comb3 W ![0, 1, -s]) (comb3 W ![-1, M, -1]) 4 0 := by
    refine s40 (vis (C.gv _).1 (C.gv _).1 C.a0p ?_ ?_) (C.fhid 1 (by simp) (by simp))
    · simp; linarith
    · simp; intro _; linarith
  refine row4 (v := comb3 W ![-1, M, -1]) (by decide) h01 h12 h24 h40 ?_ ?_ ?_ ?_ hN
  all_goals refine C.frame.turn _ _ _ _ ?_
  all_goals simp
  · linarith
  · have h := mul_nonneg C.d0.le t2
    have ee : d * (vv * y0) = (1 - e) * y0 := by rw [← C.hv]; ring
    linarith
  · have h := mul_nonneg (show 0 ≤ d + e - 1 by linarith [C.s1]) t3
    linarith
  · have h := mul_nonneg C.e0.le t4
    have ee : e * (κ * y2) = (1 - d) * y2 := by rw [← C.hk]; ring
    linarith

/-- The row of the outline `I`, `Z`, `X`, `K`, for a view and a tilt with the needed faces. -/
theorem Ctx.rowIZXK (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (u v : Fin 3 → ℝ) (h05 : Side x (comb3 W u) (comb3 W v) 0 5) (h53 : Side x (comb3 W u) (comb3 W v) 5 3) (h32 : Side x (comb3 W u) (comb3 W v) 3 2)
    (h20 : Side x (comb3 W u) (comb3 W v) 2 0)
    (y0 y1 y2 : ℝ) (t1 : 0 ≤ y0 + w * y1 + y2) (t2 : 0 ≤ (1 - r * w) * y0 + p * w * y1 + p * y2) (t3 : 0 ≤ b * y0 + b * l * y1 + (1 - a * l) * y2)
    (t4 : 0 ≤ y0 + l * y1 + y2) : 0 ≤ ⟪comb3 W u, comb3 W ![y0, y1, y2]⟫ := by
  refine row4 (v := comb3 W v) (by decide) h05 h53 h32 h20 ?_ ?_ ?_ ?_ hN
  all_goals refine C.frame.turn _ _ _ _ ?_
  all_goals simp
  · have h := mul_nonneg C.r0.le t3
    have ee : r * (b * l * y1) = b * (1 - p) * y1 := by rw [← C.hl]; ring
    have e2 : r * (a * l * y2) = a * (1 - p) * y2 := by rw [← C.hl]; ring
    linarith
  · have h := mul_nonneg (zero_le_one.trans C.a1) t2
    have ee : a * (r * w * y0) = r * (1 - b) * y0 := by rw [← C.hw]; ring
    have e2 : a * (p * w * y1) = p * (1 - b) * y1 := by rw [← C.hw]; ring
    linarith
  · have h := mul_nonneg (zero_le_one.trans C.a1) t1
    have ee : a * (w * y1) = (1 - b) * y1 := by rw [← C.hw]; ring
    linarith
  · have h := mul_nonneg C.r0.le t4
    have ee : r * (l * y1) = (1 - p) * y1 := by rw [← C.hl]; ring
    linarith

/-- `rowIZXK` at the view `K - s J`. -/
theorem Ctx.rowK_J (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    {s : ℝ} (s0 : 0 ≤ s) (sl : s * l ≤ κ) (sc : s * (1 + c1 * K) ≤ c1 * K) (sm : s * m1 ≤ m2)
    (y0 y1 y2 : ℝ) (t1 : 0 ≤ y0 + w * y1 + y2) (t2 : 0 ≤ (1 - r * w) * y0 + p * w * y1 + p * y2) (t3 : 0 ≤ b * y0 + b * l * y1 + (1 - a * l) * y2)
    (t4 : 0 ≤ y0 + l * y1 + y2) : 0 ≤ ⟪comb3 W ![0, -s, 1], comb3 W ![y0, y1, y2]⟫ := by
  have w0 : 0 < w := pos_of_mul_pos_right (C.hw ▸ sub_pos.2 C.b1') (zero_le_one.trans C.a1)
  have w1 : w < 1 := by
    have : a * w < a * 1 := by rw [C.hw, mul_one]; linarith [C.b0, C.a1]
    exact lt_of_mul_lt_mul_left this (zero_le_one.trans C.a1)
  have l0 : 0 < l := pos_of_mul_pos_right (C.hl ▸ sub_pos.2 C.p1) C.r0.le
  have l1 : l < 1 := by
    have : r * l < r * 1 := by rw [C.hl, mul_one]; linarith [C.s2]
    exact lt_of_mul_lt_mul_left this C.r0.le
  have κ0 : 0 < κ := pos_of_mul_pos_right (C.hk ▸ sub_pos.2 C.d1) C.e0.le
  have α0 : 0 < α := pos_of_mul_pos_right (C.hα ▸ sub_pos.2 C.r1) C.p0.le
  have α1 : α < 1 := by
    have : p * α < p * 1 := by rw [C.hα, mul_one]; linarith [C.s2]
    exact lt_of_mul_lt_mul_left this C.p0.le
  have τ0 : 0 ≤ τ := nonneg_of_mul_nonneg_right (C.hτ ▸ sub_nonneg.2 C.a1) C.b0
  have cK : 0 < c1 * K := mul_pos C.c1p C.Kp
  have s1 : s < 1 := by
    by_contra h
    linarith [mul_le_mul_of_nonneg_right (not_lt.1 h) (show 0 ≤ 1 + c1 * K by linarith)]
  obtain ⟨v1, hv1, hv2⟩ : ∃ v1 : ℝ, (s = 0 → v1 = -1) ∧ (s ≠ 0 → v1 = 0) := ⟨if s = 0 then -1 else 0, fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  have key : ∀ N : ℝ, 0 < N → s * N ≤ N := fun N hN => by
    have := mul_le_mul_of_nonneg_right s1.le hN.le
    linarith
  obtain ⟨-, -, s32, s20, -, -, -, -⟩ := C.solid.sides C.det (comb3 W ![0, -s, 1]) (comb3 W ![1, v1, 0])
  obtain ⟨-, -, s05, -⟩ := C.solid.sides' C.det (comb3 W ![0, -s, 1]) (comb3 W ![1, v1, 0])
  obtain ⟨-, s53⟩ := C.solid.sides_top C.det C.top C.ntop (comb3 W ![0, -s, 1]) (comb3 W ![1, v1, 0])
  have h05 : Side x (comb3 W ![0, -s, 1]) (comb3 W ![1, v1, 0]) 0 5 := by
    refine s05 (vis (C.gv _).1 (C.gv _).1 C.a0p ?_ ?_) (C.fhid 2 (by simp) (by simp))
    · simp; linarith
    · simp; intro h
      rcases eq_or_ne s 0 with z | z
      · exfalso; rw [z] at h; linarith
      · rw [hv2 z]; linarith
  have h53 : Side x (comb3 W ![0, -s, 1]) (comb3 W ![1, v1, 0]) 5 3 := by
    have mm : ∀ y : Fin 3 → ℝ, ⟪m, comb3 W y⟫ = 1 * (m0 * y 0 + m1 * y 1 + m2 * y 2) := fun y => by rw [one_mul]; exact C.mv y
    refine s53 (vis (mm _) (mm _) one_pos ?_ ?_) (hid (C.gv _).2.1 (C.gv _).2.1 C.b1p ?_ ?_)
    · simp; linarith
    · simp; intro h
      rcases eq_or_ne s 0 with z | z
      · exfalso; rw [z] at h; linarith [C.m2p]
      · rw [hv2 z]; linarith [C.m0p]
    · simp; linarith
    · simp; intro h
      have z : s = 0 := by linarith
      rw [hv1 z]; linarith
  have h32 : Side x (comb3 W ![0, -s, 1]) (comb3 W ![1, v1, 0]) 3 2 := by
    refine s32 (vis (C.gv _).2.2 (C.gv _).2.2 C.l2p ?_ ?_) (C.fhid 0 (by simp) (by simp))
    · simp; linarith [key w w0]
    · simp; intro h; linarith [mul_le_mul_of_nonneg_right s1.le w0.le]
  have h20 : Side x (comb3 W ![0, -s, 1]) (comb3 W ![1, v1, 0]) 2 0 := by
    refine s20 (C.fvis 1 (by simp [s0]) ?_) (C.thid 1 ?_ ?_)
    · simp; intro z; rw [hv1 z]; norm_num
    · simp; linarith
    · simp; intro h
      rcases eq_or_ne s 0 with z | z
      · rw [z] at h; linarith
      · rw [hv2 z]; linarith
  exact C.rowIZXK hN _ _ h05 h53 h32 h20 y0 y1 y2 t1 t2 t3 t4

/-- `rowIZXK` at the view `K + s I`. -/
theorem Ctx.rowK_I (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    {s : ℝ} (s0 : 0 ≤ s) (sα : s * α ≤ τ)
    (y0 y1 y2 : ℝ) (t1 : 0 ≤ y0 + w * y1 + y2) (t2 : 0 ≤ (1 - r * w) * y0 + p * w * y1 + p * y2) (t3 : 0 ≤ b * y0 + b * l * y1 + (1 - a * l) * y2)
    (t4 : 0 ≤ y0 + l * y1 + y2) : 0 ≤ ⟪comb3 W ![s, 0, 1], comb3 W ![y0, y1, y2]⟫ := by
  have vv0 : 0 < vv := pos_of_mul_pos_right (C.hv ▸ sub_pos.2 C.e1) C.d0.le
  have κ0 : 0 < κ := pos_of_mul_pos_right (C.hk ▸ sub_pos.2 C.d1) C.e0.le
  have α1 : α < 1 := by
    have : p * α < p * 1 := by rw [C.hα, mul_one]; linarith [C.s2]
    exact lt_of_mul_lt_mul_left this C.p0.le
  have cK : 0 < c1 * K := mul_pos C.c1p C.Kp
  obtain ⟨-, -, s32, s20, -, -, -, -⟩ := C.solid.sides C.det (comb3 W ![s, 0, 1]) (comb3 W ![1, -1, 0])
  obtain ⟨-, -, s05, -⟩ := C.solid.sides' C.det (comb3 W ![s, 0, 1]) (comb3 W ![1, -1, 0])
  obtain ⟨-, s53⟩ := C.solid.sides_top C.det C.top C.ntop (comb3 W ![s, 0, 1]) (comb3 W ![1, -1, 0])
  have h05 : Side x (comb3 W ![s, 0, 1]) (comb3 W ![1, -1, 0]) 0 5 := by
    refine s05 (vis (C.gv _).1 (C.gv _).1 C.a0p ?_ ?_) (C.fhid 2 (by simp) (by simp))
    · simp; linarith
    · simp; intro h; exfalso; linarith
  have h53 : Side x (comb3 W ![s, 0, 1]) (comb3 W ![1, -1, 0]) 5 3 := by
    have mm : ∀ y : Fin 3 → ℝ, ⟪m, comb3 W y⟫ = 1 * (m0 * y 0 + m1 * y 1 + m2 * y 2) := fun y => by rw [one_mul]; exact C.mv y
    have ms := mul_nonneg C.m0p.le s0
    refine s53 (vis (mm _) (mm _) one_pos ?_ ?_) (hid (C.gv _).2.1 (C.gv _).2.1 C.b1p ?_ ?_)
    · simp; linarith [C.m2p]
    · simp; intro h; exfalso; linarith [C.m2p]
    · simp; linarith
    · simp; intro _; linarith
  have h32 : Side x (comb3 W ![s, 0, 1]) (comb3 W ![1, -1, 0]) 3 2 := by
    refine s32 (vis (C.gv _).2.2 (C.gv _).2.2 C.l2p ?_ ?_) (C.fhid 0 (by simp [s0]) (by simp))
    · simp; linarith [mul_nonneg vv0.le s0]
    · simp; intro h; exfalso; linarith [mul_nonneg vv0.le s0]
  have h20 : Side x (comb3 W ![s, 0, 1]) (comb3 W ![1, -1, 0]) 2 0 := by
    have h := mul_nonneg cK.le s0
    refine s20 (C.fvis 1 (by simp) (by simp)) (C.thid 1 ?_ ?_)
    · simp; linarith
    · simp; intro z; rcases z with z | z | z <;> linarith [C.c1p, C.Kp]
  exact C.rowIZXK hN _ _ h05 h53 h32 h20 y0 y1 y2 t1 t2 t3 t4

/-- The row `(J - w K) · (κ I - K) ≥ 0`. -/
theorem Ctx.rowSix (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (wl : w * κ ≤ l) : 0 ≤ ⟪comb3 W ![0, 1, -w], comb3 W ![κ, 0, -1]⟫ := by
  have vv0 : 0 < vv := pos_of_mul_pos_right (C.hv ▸ sub_pos.2 C.e1) C.d0.le
  have vv1 : vv < 1 := by
    have : d * vv < d * 1 := by rw [C.hv, mul_one]; linarith [C.s1]
    exact lt_of_mul_lt_mul_left this C.d0.le
  have w0 : 0 < w := pos_of_mul_pos_right (C.hw ▸ sub_pos.2 C.b1') (zero_le_one.trans C.a1)
  have w1 : w < 1 := by
    have : a * w < a * 1 := by rw [C.hw, mul_one]; linarith [C.b0, C.a1]
    exact lt_of_mul_lt_mul_left this (zero_le_one.trans C.a1)
  have κ0 : 0 < κ := pos_of_mul_pos_right (C.hk ▸ sub_pos.2 C.d1) C.e0.le
  have κ1 : κ < 1 := by
    have : e * κ < e * 1 := by rw [C.hk, mul_one]; linarith [C.s1]
    exact lt_of_mul_lt_mul_left this C.e0.le
  have τ0 : 0 ≤ τ := nonneg_of_mul_nonneg_right (C.hτ ▸ sub_nonneg.2 C.a1) C.b0
  have c0K : 0 < c0 * K := mul_pos C.c0p C.Kp
  have c1K : 0 < c1 * K := mul_pos C.c1p C.Kp
  have c2K : 0 < c2 * K := mul_pos C.c2p C.Kp
  obtain ⟨s01, s13, -, -, -, s40, s61, -⟩ := C.solid.sides C.det (comb3 W ![0, 1, -w]) (comb3 W ![1, 0, -1])
  have h13 : Side x (comb3 W ![0, 1, -w]) (comb3 W ![1, 0, -1]) 1 3 := by
    refine s13 (vis (C.gv _).2.1 (C.gv _).2.1 C.b1p ?_ ?_) (C.fhid 0 (by simp) (by simp))
    · simp; linarith [mul_nonneg τ0 w0.le]
    · simp; intro h; exfalso; linarith [mul_nonneg τ0 w0.le]
  have h34 : Side x (comb3 W ![0, 1, -w]) (comb3 W ![1, 0, -1]) 3 4 := by
    have mm : ∀ y : Fin 3 → ℝ, ⟪m, comb3 W y⟫ = 1 * (m0 * y 0 + m1 * y 1 + m2 * y 2) := fun y => by rw [one_mul]; exact C.mv y
    refine side34 C.solid C.det C.top C.ntop _ _ (vis (mm _) (mm _) one_pos ?_ ?_) (hid (C.gv _).2.2 (C.gv _).2.2 C.l2p ?_ ?_)
    · simp; linarith [C.mw]
    · simp; intro h; exfalso; linarith [C.mw]
    · simp
    · simp; linarith
  have h40 : Side x (comb3 W ![0, 1, -w]) (comb3 W ![1, 0, -1]) 4 0 := by
    refine s40 (vis (C.gv _).1 (C.gv _).1 C.a0p ?_ ?_) (C.fhid 1 (by simp) (by simp))
    · simp; linarith
    · simp; intro _; linarith
  have X : ∀ (y0 y2 : ℝ), y0 = κ → y2 = -1 →
      0 ≤ ((a - 1) * e + b) * y0 + b * d * 0 - (a - 1) * d * y2 := by
    intro y0 y2 h0 h2
    subst h0 h2
    have h := mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 C.a1) C.e0.le) C.b0.le) κ0.le
    have h' := mul_nonneg (sub_nonneg.2 C.a1) C.d0.le
    linarith
  have eκ : e * κ = 1 - d := C.hk
  rcases lt_or_ge 0 (-w + c2 * (K * (1 + -w))) with h2 | h2
  · -- the outline `I`, `J`, `X`, `Y`
    have h01 : Side x (comb3 W ![0, 1, -w]) (comb3 W ![1, 0, -1]) 0 1 := by
      refine s01 (C.fvis 2 (by simp [w0.le]) (by simp [w0.ne'])) (C.thid 2 ?_ ?_)
      · simp; linarith
      · simp; intro h; exfalso; linarith
    refine row4 (v := comb3 W ![1, 0, -1]) (by decide) h01 h13 h34 h40 ?_ ?_ ?_ ?_ hN
    all_goals refine C.frame.turn _ _ _ _ ?_
    all_goals simp
    · have h := mul_nonneg C.b0.le (add_nonneg κ0.le τ0)
      have ee : b * (κ + τ) = b * κ + (a - 1) := by rw [← C.hτ]; ring
      linarith
    · have h := X κ (-1) rfl rfl
      linarith
    · have ee : a * (e * κ) = a * (1 - d) := by rw [eκ]
      linarith
    · linarith
  · -- the outline `Y`, `I`, `T`, `J`, `X`
    obtain ⟨-, -, -, s60⟩ := C.solid.sides' C.det (-comb3 W ![0, 1, -w]) (-comb3 W ![1, 0, -1])
    have h06 : Side x (comb3 W ![0, 1, -w]) (comb3 W ![1, 0, -1]) 0 6 := by
      have neg : ∀ y : Fin 3 → ℝ, -comb3 W y = comb3 W (fun i => -y i) := fun y => by simp only [comb3]; module
      refine side_rev (s60 ?_ ?_)
      · rw [neg, neg]
        refine C.tvis 1 ?_ ?_
        · simp; linarith [mul_pos c1K (sub_pos.2 w1)]
        · simp; intro h; exfalso; linarith [mul_pos c1K (sub_pos.2 w1)]
      · rw [neg, neg]
        refine C.thid 2 ?_ ?_
        · simp; linarith
        · simp
    have h61 : Side x (comb3 W ![0, 1, -w]) (comb3 W ![1, 0, -1]) 6 1 := by
      refine s61 (C.tvis 2 ?_ ?_) (C.thid 0 ?_ ?_)
      · simp; linarith
      · simp
      · simp; linarith [mul_pos c0K (sub_pos.2 w1)]
      · simp
    refine row5 (v := comb3 W ![1, 0, -1]) (by decide) h40 h06 h61 h13 h34 ?_ ?_ ?_ ?_ ?_ hN
    all_goals refine C.frame.turn _ _ _ _ ?_
    all_goals simp
    · have ee : c1 * (e * κ) = c1 * (1 - d) := by rw [eκ]
      linarith
    · have hc : c0 + c1 + c2 < 1 := by
        by_contra h
        linarith [mul_nonneg C.Kp.le (show 0 ≤ c0 + c1 + c2 - 1 by linarith), C.Kc]
      have h := mul_nonneg C.c2p.le (sub_nonneg.2 κ1.le)
      linarith
    · have h := mul_nonneg (add_nonneg (mul_nonneg (show 0 ≤ 1 - c1 by
        by_contra h
        linarith [mul_nonneg C.Kp.le (show 0 ≤ c0 + c1 + c2 - 1 by linarith [C.c0p, C.c2p]), C.Kc]) C.b0.le)
        (mul_nonneg C.c2p.le (sub_nonneg.2 C.a1))) κ0.le
      have h' := mul_nonneg C.c0p.le (sub_nonneg.2 C.a1)
      linarith
    · have h := X κ (-1) rfl rfl
      linarith
    · have ee : a * (e * κ) = a * (1 - d) := by rw [eκ]
      linarith

/-! ## The three tests in the frame -/

/-- An inner product without the term `I · I`, divided by `J · K`. -/
theorem row_expr {x0 y0 x1 x2 y1 y2 : ℝ} (N0 : 0 < ⟪W 1, W 2⟫) (h : 0 ≤ ⟪comb3 W ![x0, x1, x2], comb3 W ![y0, y1, y2]⟫) (z : x0 * y0 = 0) :
    0 ≤ x1 * y1 * (⟪W 1, W 1⟫ / ⟪W 1, W 2⟫) + x2 * y2 * (⟪W 2, W 2⟫ / ⟪W 1, W 2⟫) + (x0 * y1 + x1 * y0) * (⟪W 0, W 1⟫ / ⟪W 1, W 2⟫)
      + (x0 * y2 + x2 * y0) * (⟪W 0, W 2⟫ / ⟪W 1, W 2⟫) + (x1 * y2 + x2 * y1) := by
  refine nonneg_of_mul_nonneg_right (h.trans_eq ?_) N0
  rw [gram3, z]; field_simp; ring

/-- `J · K` is positive: `J` is inside the cone of the row at `K`. -/
theorem Ctx.pos (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    0 < ⟪W 1, W 2⟫ := by
  have w0 : 0 < w := pos_of_mul_pos_right (C.hw ▸ sub_pos.2 C.b1') (zero_le_one.trans C.a1)
  have l0 : 0 < l := pos_of_mul_pos_right (C.hl ▸ sub_pos.2 C.p1) C.r0.le
  have κ0 : 0 < κ := pos_of_mul_pos_right (C.hk ▸ sub_pos.2 C.d1) C.e0.le
  have τ0 : 0 ≤ τ := nonneg_of_mul_nonneg_right (C.hτ ▸ sub_nonneg.2 C.a1) C.b0
  obtain ⟨ε, ε0, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ w ∧ ε ≤ p * w / p ∧ ε * |1 - a * l| ≤ b * l ∧ ε ≤ l := by
    have bl : 0 < b * l := mul_pos C.b0 l0
    have A : 0 < |1 - a * l| + 1 := by positivity
    refine ⟨min (min w l) (b * l / (|1 - a * l| + 1)), lt_min (lt_min w0 l0) (div_pos bl A), (min_le_left _ _).trans (min_le_left _ _), ?_, ?_,
      (min_le_left _ _).trans (min_le_right _ _)⟩
    · rw [mul_div_cancel_left₀ _ C.p0.ne']; exact (min_le_left _ _).trans (min_le_left _ _)
    · have h := (le_div_iff₀ A).1 (min_le_right (min w l) (b * l / (|1 - a * l| + 1)))
      have : 0 ≤ min (min w l) (b * l / (|1 - a * l| + 1)) := (lt_min (lt_min w0 l0) (div_pos bl A)).le
      linarith
  have e2' : ε ≤ w := e1
  have H := C.rowK_J hN (s := 0) le_rfl (by simpa using κ0.le) (by simpa using (mul_pos C.c1p C.Kp).le) (by simpa using C.m2p.le) 0 1 (-ε)
    (by linarith) (by linarith [mul_le_mul_of_nonneg_left e2' C.p0.le])
    (by linarith [mul_le_mul_of_nonneg_left (le_abs_self (1 - a * l)) ε0.le]) (by linarith)
  rw [neg_zero, gram3] at H
  have K0 : 0 ≤ ⟪W 2, W 2⟫ := real_inner_self_nonneg
  have Kne : 0 < ⟪W 2, W 2⟫ := by
    refine real_inner_self_pos.2 fun h => ?_
    have := (C.fv ![0, 0, 1]).2.2
    simp [comb3, h, C.c2p.ne'] at this
  have := mul_pos ε0 Kne
  linarith

theorem Ctx.testS (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (lw : l ≤ w) (wl : w * κ ≤ l) (wc : w * (1 + c2 * K) ≤ c2 * K) : False := by
  have vv0 : 0 < vv := pos_of_mul_pos_right (C.hv ▸ sub_pos.2 C.e1) C.d0.le
  have w0 : 0 < w := pos_of_mul_pos_right (C.hw ▸ sub_pos.2 C.b1') (zero_le_one.trans C.a1)
  have w1 : w < 1 := by
    have : a * w < a * 1 := by rw [C.hw, mul_one]; linarith [C.b0, C.a1]
    exact lt_of_mul_lt_mul_left this (zero_le_one.trans C.a1)
  have l0 : 0 < l := pos_of_mul_pos_right (C.hl ▸ sub_pos.2 C.p1) C.r0.le
  have κ0 : 0 < κ := pos_of_mul_pos_right (C.hk ▸ sub_pos.2 C.d1) C.e0.le
  have κ1 : κ < 1 := by
    have : e * κ < e * 1 := by rw [C.hk, mul_one]; linarith [C.s1]
    exact lt_of_mul_lt_mul_left this C.e0.le
  have vv1 : vv < 1 := by
    have : d * vv < d * 1 := by rw [C.hv, mul_one]; linarith [C.s1]
    exact lt_of_mul_lt_mul_left this C.d0.le
  have α0 : 0 < α := pos_of_mul_pos_right (C.hα ▸ sub_pos.2 C.r1) C.p0.le
  have τ0 : 0 ≤ τ := nonneg_of_mul_nonneg_right (C.hτ ▸ sub_nonneg.2 C.a1) C.b0
  have c1K : 0 < c1 * K := mul_pos C.c1p C.Kp
  have N0 := C.pos hN
  obtain ⟨σ, σ0, σc, σα, σv⟩ : ∃ σ : ℝ, 0 < σ ∧ σ * (1 + c1 * K) ≤ c1 * K ∧ σ ≤ α ∧ σ * w ≤ vv := by
    refine ⟨min (c1 * K / (1 + c1 * K)) (min α (vv / w)), lt_min (div_pos c1K (by linarith)) (lt_min α0 (div_pos vv0 w0)), ?_,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    · exact (le_div_iff₀ (by linarith)).1 (min_le_left _ _)
    · exact (le_div_iff₀ w0).1 ((min_le_right _ _).trans (min_le_right _ _))
  have σ1 : σ < 1 := by
    by_contra h
    linarith [mul_le_mul_of_nonneg_right (not_lt.1 h) (show 0 ≤ 1 + c1 * K by linarith)]
  have R1 := row_expr N0 (C.rowIJXK hN σ0 σ1 σc σα σv 0 1 (-w) (by linarith [mul_nonneg τ0 w0.le]) le_rfl (by linarith) (by linarith)) (by ring)
  have RJ := row_expr N0 (C.rowIJKY hN (s := 0) le_rfl w0.le (by simpa using (mul_pos C.c2p C.Kp).le) (by simpa using l0.le) 0 1 (-1)
    (by linarith) (by linarith) (by norm_num) (by linarith)) (by ring)
  have RS := row_expr N0 (C.rowIJKY hN (s := w) w0.le le_rfl wc wl (-κ) 0 1 (by linarith) (by linarith [mul_lt_of_lt_one_left κ0 vv1])
    le_rfl (by linarith)) (by ring)
  have RL := row_expr N0 (C.rowK_J hN (s := 0) le_rfl (by simpa using κ0.le) (by simpa using c1K.le) (by simpa using C.m2p.le) 0 (-1) w
    (by linarith) (by linarith) (by
      have h : (1 - a * l) * w - b * l = w - l := by linear_combination -l * C.hw
      linarith) (by linarith)) (by ring)
  have dv : ⟪W 1, W 2⟫ / ⟪W 1, W 2⟫ = 1 := div_self N0.ne'
  exact algS (w := w) (κ := κ) (σ := σ) (x := ⟪W 0, W 2⟫ / ⟪W 1, W 2⟫) (y := ⟪W 2, W 2⟫ / ⟪W 1, W 2⟫) (IJ := ⟪W 0, W 1⟫ / ⟪W 1, W 2⟫)
    (JJ := ⟪W 1, W 1⟫ / ⟪W 1, W 2⟫) w1 κ0 σ0 (by linarith) (by linarith) (by linarith) (by linarith)

theorem Ctx.testP (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (wl : w ≤ l) {lam : ℝ} (lam0 : 0 ≤ lam) (lc : lam * (1 + c1 * K) ≤ c1 * K) (lk : lam * l ≤ κ) (lm : lam * m1 ≤ m2)
    (test : max 0 (1 - lam / κ) * ((l - w) / (b * l)) < lam * w * (1 / l - 1)) : False := by
  have w0 : 0 < w := pos_of_mul_pos_right (C.hw ▸ sub_pos.2 C.b1') (zero_le_one.trans C.a1)
  have w1 : w < 1 := by
    have : a * w < a * 1 := by rw [C.hw, mul_one]; linarith [C.b0, C.a1]
    exact lt_of_mul_lt_mul_left this (zero_le_one.trans C.a1)
  have l0 : 0 < l := pos_of_mul_pos_right (C.hl ▸ sub_pos.2 C.p1) C.r0.le
  have l1 : l < 1 := by
    have : r * l < r * 1 := by rw [C.hl, mul_one]; linarith [C.s2]
    exact lt_of_mul_lt_mul_left this C.r0.le
  have κ0 : 0 < κ := pos_of_mul_pos_right (C.hk ▸ sub_pos.2 C.d1) C.e0.le
  have κ1 : κ < 1 := by
    have : e * κ < e * 1 := by rw [C.hk, mul_one]; linarith [C.s1]
    exact lt_of_mul_lt_mul_left this C.e0.le
  have vv1 : vv < 1 := by
    have : d * vv < d * 1 := by rw [C.hv, mul_one]; linarith [C.s1]
    exact lt_of_mul_lt_mul_left this C.d0.le
  have N0 := C.pos hN
  have wk : w * κ ≤ l := (mul_le_of_le_one_right w0.le κ1.le).trans wl
  have rl := mul_nonneg C.r0.le (sub_nonneg.2 wl)
  have al := mul_nonneg (zero_le_one.trans C.a1) (sub_nonneg.2 wl)
  have RJI := row_expr N0 (C.rowIJKY hN (s := 0) le_rfl w0.le (by simpa using (mul_pos C.c2p C.Kp).le) (by simpa using l0.le) (-1) 1 0
    (by linarith) (by linarith) (by norm_num) (by linarith)) (by ring)
  have RJK := row_expr N0 (C.rowIJKY hN (s := 0) le_rfl w0.le (by simpa using (mul_pos C.c2p C.Kp).le) (by simpa using l0.le) 0 1 (-1)
    (by linarith) (by linarith) (by norm_num) (by linarith)) (by ring)
  have e3 : b * l - (1 - a * l) * w = l - w := by linear_combination l * C.hw
  have RU := row_expr N0 (C.rowK_J hN (s := lam) lam0 lk lc lm 0 1 (-w) (by linarith) (by linarith) (by linarith) (by linarith)) (by ring)
  have RIZ := row_expr N0 (C.rowK_J hN (s := 0) le_rfl (by simpa using κ0.le) (by simpa using (mul_pos C.c1p C.Kp).le) (by simpa using C.m2p.le)
    (1 - p) (-r) 0 (by
      have h : (1 - p) + w * -r = r * (l - w) := by linear_combination -C.hl
      linarith) (by
      have h : (1 - r * w) * (1 - p) + p * w * -r = r * (l - w) := by linear_combination -C.hl
      linarith) (by
      have h : b * (1 - p) + b * l * -r = 0 := by linear_combination -b * C.hl
      linarith) (by
      have h : (1 - p) + l * -r = 0 := by linear_combination -C.hl
      linarith)) (by ring)
  have RXZ := row_expr N0 (C.rowK_J hN (s := 0) le_rfl (by simpa using κ0.le) (by simpa using (mul_pos C.c1p C.Kp).le) (by simpa using C.m2p.le)
    (-p) (a - r) b (by
      have h : -p + w * (a - r) + b = r * (l - w) := by linear_combination C.hw - C.hl
      linarith) (by
      have h : (1 - r * w) * -p + p * w * (a - r) + p * b = 0 := by linear_combination p * C.hw
      linarith) (by
      have h : b * -p + b * l * (a - r) + (1 - a * l) * b = 0 := by linear_combination -b * C.hl
      linarith) (by
      have h : -p + l * (a - r) + b = a * (l - w) := by linear_combination C.hw - C.hl
      linarith)) (by ring)
  have R6 := row_expr N0 (C.rowSix hN wk) (by ring)
  have dv : ⟪W 1, W 2⟫ / ⟪W 1, W 2⟫ = 1 := div_self N0.ne'
  exact algP (a := a) (b := b) (p := p) (r := r) (w := w) (l := l) (κ := κ) (lam := lam) (x := ⟪W 0, W 2⟫ / ⟪W 1, W 2⟫) (y := ⟪W 2, W 2⟫ / ⟪W 1, W 2⟫)
    (IJ := ⟪W 0, W 1⟫ / ⟪W 1, W 2⟫) (JJ := ⟪W 1, W 1⟫ / ⟪W 1, W 2⟫) C.b0 w0 l0 C.r0 C.p0 κ0 lam0 C.hw C.hl
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) w1 test

theorem Ctx.testN (C : Ctx x W P0 q T F G m a b d e p r c0 c1 c2 K w l κ α vv τ a0 b1 l2 m0 m1 m2) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (lw : l ≤ w) {σ θ lam ρ N' M A B Cc Pm : ℝ} (σ0 : 0 < σ) (σc : σ * (1 + c1 * K) ≤ c1 * K) (σα : σ ≤ α) (σv : σ * w ≤ vv)
    (θ0 : 0 ≤ θ) (θw : θ ≤ w) (θc : θ * (1 + c2 * K) ≤ c2 * K) (θl : θ * κ ≤ l)
    (lam0 : 0 ≤ lam) (lc : lam * (1 + c1 * K) ≤ c1 * K) (lk : lam * l ≤ κ) (lm : lam * m1 ≤ m2)
    (hρ : ρ = τ / α) (hN' : N' = b / (p * w)) (hM : M = (1 / w - r) / p)
    (hA : A = θ / w + κ * (w - θ) * N') (hB : B = (w - θ) * (1 / w - κ * M)) (hC : Cc = 1 - σ * (1 + w * N' * ρ))
    (hPm : Pm = if 0 < Cc then max (σ * (1 - w)) (σ * w * (M - 1) / Cc) else σ * (1 - w))
    (test : Cc * Pm < σ * w * (M - 1) ∨ B < (κ + ρ * A) * Pm ∨ 1 < l * (M + N' * ρ * Pm) + lam * (1 - l) * max 1 (Pm + w * (M + N' * ρ * Pm))) :
    False := by
  have w0 : 0 < w := pos_of_mul_pos_right (C.hw ▸ sub_pos.2 C.b1') (zero_le_one.trans C.a1)
  have w1 : w < 1 := by
    have : a * w < a * 1 := by rw [C.hw, mul_one]; linarith [C.b0, C.a1]
    exact lt_of_mul_lt_mul_left this (zero_le_one.trans C.a1)
  have l0 : 0 < l := pos_of_mul_pos_right (C.hl ▸ sub_pos.2 C.p1) C.r0.le
  have l1 : l < 1 := by
    have : r * l < r * 1 := by rw [C.hl, mul_one]; linarith [C.s2]
    exact lt_of_mul_lt_mul_left this C.r0.le
  have κ0 : 0 < κ := pos_of_mul_pos_right (C.hk ▸ sub_pos.2 C.d1) C.e0.le
  have κ1 : κ < 1 := by
    have : e * κ < e * 1 := by rw [C.hk, mul_one]; linarith [C.s1]
    exact lt_of_mul_lt_mul_left this C.e0.le
  have vv1 : vv < 1 := by
    have : d * vv < d * 1 := by rw [C.hv, mul_one]; linarith [C.s1]
    exact lt_of_mul_lt_mul_left this C.d0.le
  have α0 : 0 < α := pos_of_mul_pos_right (C.hα ▸ sub_pos.2 C.r1) C.p0.le
  have τ0 : 0 ≤ τ := nonneg_of_mul_nonneg_right (C.hτ ▸ sub_nonneg.2 C.a1) C.b0
  have ρ0 : 0 ≤ ρ := hρ ▸ div_nonneg τ0 α0.le
  have ρα : ρ * α ≤ τ := by rw [hρ, div_mul_cancel₀ _ α0.ne']
  have c1K : 0 < c1 * K := mul_pos C.c1p C.Kp
  have N0 := C.pos hN
  have σ1 : σ < 1 := by
    by_contra h
    linarith [mul_le_mul_of_nonneg_right (not_lt.1 h) (show 0 ≤ 1 + c1 * K by linarith)]
  have rl := mul_nonneg C.r0.le (sub_nonneg.2 lw)
  have al := mul_nonneg (zero_le_one.trans C.a1) (sub_nonneg.2 lw)
  have R1 := row_expr N0 (C.rowIJXK hN σ0 σ1 σc σα σv 0 1 (-w) (by linarith [mul_nonneg τ0 w0.le]) le_rfl (by linarith) (by linarith)) (by ring)
  have RJI := row_expr N0 (C.rowIJKY hN (s := 0) le_rfl w0.le (by simpa using (mul_pos C.c2p C.Kp).le) (by simpa using l0.le) (-1) 1 0
    (by linarith) (by linarith) (by norm_num) (by linarith)) (by ring)
  have RJK := row_expr N0 (C.rowIJKY hN (s := 0) le_rfl w0.le (by simpa using (mul_pos C.c2p C.Kp).le) (by simpa using l0.le) 0 1 (-1)
    (by linarith) (by linarith) (by norm_num) (by linarith)) (by ring)
  have R3 := row_expr N0 (C.rowIJKY hN (s := θ) θ0 θw θc θl (-κ) 0 1 (by linarith) (by linarith [mul_lt_of_lt_one_left κ0 vv1])
    le_rfl (by linarith)) (by ring)
  have e3 : (1 - a * l) * w - b * l = w - l := by linear_combination -l * C.hw
  have R5 := row_expr N0 (C.rowK_I hN (s := ρ) ρ0 ρα 0 (-1) w (by linarith) (by linarith) (by linarith) (by linarith)) (by ring)
  have z1 : (p - 1) + w * r = r * (w - l) := by linear_combination C.hl
  have z2 : (1 - r * w) * (p - 1) + p * w * r = r * (w - l) := by linear_combination C.hl
  have z3 : b * (p - 1) + b * l * r = 0 := by linear_combination b * C.hl
  have z4 : (p - 1) + l * r = 0 := by linear_combination C.hl
  have RZI := row_expr N0 (C.rowK_J hN (s := 0) le_rfl (by simpa using κ0.le) (by simpa using c1K.le) (by simpa using C.m2p.le)
    (p - 1) r 0 (by linarith) (by linarith) (by linarith) (by linarith)) (by ring)
  have RZ := row_expr N0 (C.rowK_J hN (s := lam) lam0 lk lc lm (p - 1) r 0 (by linarith) (by linarith) (by linarith) (by linarith)) (by ring)
  have RZX := row_expr N0 (C.rowK_J hN (s := 0) le_rfl (by simpa using κ0.le) (by simpa using c1K.le) (by simpa using C.m2p.le)
    p (r - a) (-b) (by
      have h : p + w * (r - a) + -b = r * (w - l) := by linear_combination -C.hw + C.hl
      linarith) (by
      have h : (1 - r * w) * p + p * w * (r - a) + p * -b = 0 := by linear_combination -p * C.hw
      linarith) (by
      have h : b * p + b * l * (r - a) + (1 - a * l) * -b = 0 := by linear_combination b * C.hl
      linarith) (by
      have h : p + l * (r - a) + -b = a * (w - l) := by linear_combination -C.hw + C.hl
      linarith)) (by ring)
  have dv : ⟪W 1, W 2⟫ / ⟪W 1, W 2⟫ = 1 := div_self N0.ne'
  have pl : p - 1 = -(r * l) := by linear_combination C.hl
  have RZ' : 0 ≤ -l * (⟪W 0, W 2⟫ / ⟪W 1, W 2⟫) + 1 + lam * l * (⟪W 0, W 1⟫ / ⟪W 1, W 2⟫) - lam * (⟪W 1, W 1⟫ / ⟪W 1, W 2⟫) := by
    refine nonneg_of_mul_nonneg_right (RZ.trans_eq ?_) C.r0
    rw [pl]; ring
  exact algN (a := a) (b := b) (p := p) (r := r) (w := w) (l := l) (κ := κ) (ρ := ρ) (N' := N') (M := M) (A := A) (B := B) (C := Cc) (σ := σ) (τ := θ)
    (lam := lam) (Pm := Pm) (x := ⟪W 0, W 2⟫ / ⟪W 1, W 2⟫) (y := ⟪W 2, W 2⟫ / ⟪W 1, W 2⟫)
    (IJ := ⟪W 0, W 1⟫ / ⟪W 1, W 2⟫) (JJ := ⟪W 1, W 1⟫ / ⟪W 1, W 2⟫) C.b0 w0 w1 l0 l1 C.r0 C.p0 κ0 ρ0 σ0.le θ0 θw lam0 C.hw C.hl hN' hM hA hB hC hPm
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) RZ' test

end Rows

/-! ## The frame for a solid with all its faces -/

/-- The numbering `0`, `1`, `2`, with a positive determinant of the edges at the tip. -/
theorem exists_ctx {p : Fin 3 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} {m : ℝ³} (M : Model (pts p q) q n c h t f g m)
    (hD : 0 < det3 (p 0) (p 1) (p 2)) (hc : c 0 + c 1 + c 2 < 1) {a b d e e20 e21 K w l κ α vv τ : ℝ}
    (E01 : SixVertices.coef q c 0 1 = a) (E02 : SixVertices.coef q c 0 2 = b) (E10 : SixVertices.coef q c 1 0 = d) (E12 : SixVertices.coef q c 1 2 = e)
    (E20 : SixVertices.coef q c 2 0 = e20) (E21 : SixVertices.coef q c 2 1 = e21) (a1 : 1 ≤ a) (b1' : b < 1) (d1 : d < 1) (e1 : e < 1) (p1 : e20 < 1) (r1 : e21 < 1)
    (hK : (1 - (c 0 + c 1 + c 2))⁻¹ = K) (ew : (1 - b) / a = w) (el : (1 - e20) / e21 = l) (ek : (1 - d) / e = κ) (eα : (1 - e21) / e20 = α)
    (ev : (1 - e) / d = vv) (eτ : (a - 1) / b = τ) :
    ∃ (W : Fin 3 → ℝ³) (P0 : ℝ³) (a0 b1 l2 m0 m1 m2 : ℝ), Ctx (pts p q) W P0 q t f g m a b d e e20 e21 (c 0) (c 1) (c 2) K w l κ α vv τ a0 b1 l2 m0 m1 m2
      ∧ a0 * (a * l + κ * (b - 1)) = n 0 0 * q 0 0 + n 0 1 * q 0 1 + n 0 2 * q 0 2 - n 0 2 := by
  obtain ⟨H, S, hDx, hm, nm, gn, ⟨f0, f1, f2⟩, -⟩ := M
  have x0 : pts p q 0 - pts p q 6 = p 0 := sub_zero _
  have x1 : pts p q 1 - pts p q 6 = p 1 := sub_zero _
  have x2 : pts p q 2 - pts p q 6 = p 2 := sub_zero _
  obtain ⟨R0, hR0⟩ : ∃ R, R = q 0 0 + q 0 1 + q 0 2 - 1 := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R, R = q 1 0 + q 1 1 + q 1 2 - 1 := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R, R = q 2 0 + q 2 1 + q 2 2 - 1 := ⟨_, rfl⟩
  have Rq : ∀ i, ∑ j, q i j - 1 = ![R0, R1, R2] i := fun i => by
    fin_cases i <;> simp [Fin.sum_univ_three, hR0, hR1, hR2]
  have Rp : ∀ i, 0 < ![R0, R1, R2] i := fun i => Rq i ▸ LargeCoordinates.Shape.R_pos S i
  have r0 : 0 < R0 := Rp 0
  have r1' : 0 < R1 := Rp 1
  have r2 : 0 < R2 := Rp 2
  have dg : ∀ i, c i * ![R0, R1, R2] i = q i i := fun i => Rq i ▸ S.diag i
  have d00 : c 0 * R0 = q 0 0 := dg 0
  have d11 : c 1 * R1 = q 1 1 := dg 1
  have d22 : c 2 * R2 = q 2 2 := dg 2
  have pos : ∀ i j, i ≠ j → 0 < SixVertices.coef q c i j := fun i j h => SixVertices.coef_pos S h
  have ee : ∀ i j, SixVertices.coef q c i j = q i j - c j * ![R0, R1, R2] i := fun i j => by rw [SixVertices.coef, Rq]
  have q01e : q 0 1 = a + c 1 * R0 := by rw [← E01, ee]; simp
  have q02e : q 0 2 = b + c 2 * R0 := by rw [← E02, ee]; simp
  have q10e : q 1 0 = d + c 0 * R1 := by rw [← E10, ee]; simp
  have q12e : q 1 2 = e + c 2 * R1 := by rw [← E12, ee]; simp
  have q20e : q 2 0 = e20 + c 0 * R2 := by rw [← E20, ee]; simp
  have q21e : q 2 1 = e21 + c 1 * R2 := by rw [← E21, ee]; simp
  have c0p := S.c_pos 0
  have c1p := S.c_pos 1
  have c2p := S.c_pos 2
  have Kp : 0 < K := hK ▸ inv_pos.2 (by linarith)
  have Kc : K * (1 - (c 0 + c 1 + c 2)) = 1 := by rw [← hK]; exact inv_mul_cancel₀ (by linarith)
  have s0e : a + b = 1 + (1 - (c 0 + c 1 + c 2)) * R0 := by linear_combination -q01e - q02e - hR0 + d00
  have s1e : d + e = 1 + (1 - (c 0 + c 1 + c 2)) * R1 := by linear_combination -q10e - q12e - hR1 + d11
  have s2e : e20 + e21 = 1 + (1 - (c 0 + c 1 + c 2)) * R2 := by linear_combination -q20e - q21e - hR2 + d22
  have dp : ∀ R : ℝ, 0 < R → 0 < (1 - (c 0 + c 1 + c 2)) * R := fun R hR => mul_pos (by linarith) hR
  have ap : 0 < a := by linarith
  have b0 : 0 < b := E02 ▸ pos 0 2 (by decide)
  have d0 : 0 < d := E10 ▸ pos 1 0 (by decide)
  have e0 : 0 < e := E12 ▸ pos 1 2 (by decide)
  have p0 : 0 < e20 := E20 ▸ pos 2 0 (by decide)
  have r0' : 0 < e21 := E21 ▸ pos 2 1 (by decide)
  have ds0 : 1 < a + b := by linarith [dp R0 r0]
  have ds1 : 1 < d + e := by linarith [dp R1 r1']
  have ds2 : 1 < e20 + e21 := by linarith [dp R2 r2]
  have hw : a * w = 1 - b := by rw [← ew]; field_simp
  have hl : e21 * l = 1 - e20 := by rw [← el]; field_simp
  have hk : e * κ = 1 - d := by rw [← ek]; field_simp
  have hα : e20 * α = 1 - e21 := by rw [← eα]; field_simp
  have hv : d * vv = 1 - e := by rw [← ev]; field_simp
  have hτ : b * τ = a - 1 := by rw [← eτ]; field_simp
  have w0 : 0 < w := ew ▸ div_pos (by linarith) ap
  have l0 : 0 < l := el ▸ div_pos (by linarith) r0'
  have κ0 : 0 < κ := ek ▸ div_pos (by linarith) e0
  have α0 : 0 < α := eα ▸ div_pos (by linarith) p0
  have vv0 : 0 < vv := ev ▸ div_pos (by linarith) d0
  have l1 : l < 1 := by rw [← el, div_lt_one r0']; linarith
  have α1 : α < 1 := by rw [← eα, div_lt_one p0]; linarith
  have vv1 : vv < 1 := by rw [← ev, div_lt_one d0]; linarith
  obtain ⟨z, hz'⟩ : ∃ z, z = c 0 • p 0 + c 1 • p 1 + c 2 • p 2 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Fin 3 → ℝ³, W = fun i => p i + K • z := ⟨_, rfl⟩
  have key : ∀ y : Fin 3 → ℝ, comb3 W y = y 0 • p 0 + y 1 • p 1 + y 2 • p 2 + (K * (y 0 + y 1 + y 2)) • z := fun y => by
    simp only [comb3, hW]; module
  have F : Frame (fun i => if i = 6 then -(K • z) + comb3 W ![c 0, c 1, c 2] else pts p q i) W (-(K • z))
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, a, b], ![d, 0, e], ![e20, e21, 0], ![c 0, c 1, c 2]] := by
    constructor
    swap
    · have k : det3 (W 0) (W 1) (W 2) = (1 + K * (c 0 + c 1 + c 2)) * det3 (p 0) (p 1) (p 2) := by
        simp only [hW, hz', det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [k, show 1 + K * (c 0 + c 1 + c 2) = K by linear_combination -Kc]
      exact mul_pos Kp hD
    intro i
    fin_cases i <;> simp [pts, key, Fin.sum_univ_three, hz']
    · match_scalars <;> ring
    · match_scalars <;> ring
    · match_scalars <;> ring
    · rw [q02e, q01e, ← d00]
      match_scalars
      · linear_combination (-(c 0 * K)) * s0e - c 0 * R0 * Kc
      · linear_combination (-(c 1 * K)) * s0e - c 1 * R0 * Kc
      · linear_combination (-(c 2 * K)) * s0e - c 2 * R0 * Kc
    · rw [q10e, q12e, ← d11]
      match_scalars
      · linear_combination (-(c 0 * K)) * s1e - c 0 * R1 * Kc
      · linear_combination (-(c 1 * K)) * s1e - c 1 * R1 * Kc
      · linear_combination (-(c 2 * K)) * s1e - c 2 * R1 * Kc
    · rw [q20e, q21e, ← d22]
      match_scalars
      · linear_combination (-(c 0 * K)) * s2e - c 0 * R2 * Kc
      · linear_combination (-(c 1 * K)) * s2e - c 1 * R2 * Kc
      · linear_combination (-(c 2 * K)) * s2e - c 2 * R2 * Kc
  have x6 : (fun i => if i = 6 then -(K • z) + comb3 W ![c 0, c 1, c 2] else pts p q i) = pts p q := by
    funext i
    split
    · rename_i k
      subst k
      rw [key, show pts p q 6 = 0 from rfl]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [← hz']
      match_scalars
      linear_combination -Kc
    · rfl
  rw [x6] at F
  have val : ∀ (N : ℝ³) (y : Fin 3 → ℝ) (n0 n1 n2 : ℝ), ⟪N, p 0⟫ = n0 → ⟪N, p 1⟫ = n1 → ⟪N, p 2⟫ = n2 →
      ⟪N, comb3 W y⟫ = y 0 * n0 + y 1 * n1 + y 2 * n2 + K * (y 0 + y 1 + y 2) * (c 0 * n0 + c 1 * n1 + c 2 * n2) := by
    intro N y n0 n1 n2 h0 h1 h2
    rw [key, inner_add_right, comb, real_inner_smul_right, hz', comb, h0, h1, h2]
  have zero : ∀ (N : ℝ³) (s : Finset (Fin 7)), IsOuterNormal (pts p q) s N → ∀ j ∈ s, (6 : Fin 7) ∈ s → ⟪N, pts p q j - pts p q 6⟫ = 0 :=
    fun N s hN j hj h6 => inner_eq hN h6 hj
  have tv : ∀ y : Fin 3 → ℝ, ⟪t 0, comb3 W y⟫ = -(y 0 + c 0 * (K * (y 0 + y 1 + y 2))) ∧ ⟪t 1, comb3 W y⟫ = -(y 1 + c 1 * (K * (y 0 + y 1 + y 2)))
      ∧ ⟪t 2, comb3 W y⟫ = -(y 2 + c 2 * (K * (y 0 + y 1 + y 2))) := by
    intro y
    refine ⟨?_, ?_, ?_⟩
    · rw [val (t 0) y (-1) 0 0 (x0 ▸ H.nt0) (x1 ▸ zero _ _ H.t0 1 (by decide) (by decide)) (x2 ▸ zero _ _ H.t0 2 (by decide) (by decide))]; ring
    · rw [val (t 1) y 0 (-1) 0 (x0 ▸ zero _ _ H.t1 0 (by decide) (by decide)) (x1 ▸ H.nt1) (x2 ▸ zero _ _ H.t1 2 (by decide) (by decide))]; ring
    · rw [val (t 2) y 0 0 (-1) (x0 ▸ zero _ _ H.t2 0 (by decide) (by decide)) (x1 ▸ zero _ _ H.t2 1 (by decide) (by decide)) (x2 ▸ H.nt2)]; ring
  have fv : ∀ y : Fin 3 → ℝ, ⟪f 0, comb3 W y⟫ = -(y 0 / c 0) ∧ ⟪f 1, comb3 W y⟫ = -(y 1 / c 1) ∧ ⟪f 2, comb3 W y⟫ = -(y 2 / c 2) := by
    intro y
    have w0' : ⟪f 0, p 2⟫ = 1 := x2 ▸ (same H.f0 (i := 1) (j := 2) (by decide) (by decide)).trans H.nf0
    have w1' : ⟪f 1, p 0⟫ = 1 := x0 ▸ (same H.f1 (i := 2) (j := 0) (by decide) (by decide)).trans H.nf1
    have w2' : ⟪f 2, p 1⟫ = 1 := x1 ▸ (same H.f2 (i := 0) (j := 1) (by decide) (by decide)).trans H.nf2
    rw [x0] at f0; rw [x1] at f1; rw [x2] at f2
    refine ⟨?_, ?_, ?_⟩
    · rw [val (f 0) y _ 1 1 f0 (x1 ▸ H.nf0) w0']
      field_simp
      linear_combination (-(c 0 * (y 0 + y 1 + y 2))) * Kc
    · rw [val (f 1) y 1 _ 1 w1' f1 (x2 ▸ H.nf1)]
      field_simp
      linear_combination (-(c 1 * (y 0 + y 1 + y 2))) * Kc
    · rw [val (f 2) y 1 1 _ (x0 ▸ H.nf2) w2' f2]
      field_simp
      linear_combination (-(c 2 * (y 0 + y 1 + y 2))) * Kc
  have val2 : ∀ (N : ℝ³) (S : Finset (Fin 7)), IsOuterNormal (pts p q) S N → ∀ i ∈ S, ∀ j, ∀ y : Fin 3 → ℝ,
      (∀ k, y k = ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, a, b], ![d, 0, e], ![e20, e21, 0], ![c 0, c 1, c 2]] j k
        - ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, a, b], ![d, 0, e], ![e20, e21, 0], ![c 0, c 1, c 2]] i k) →
      (j ∈ S → y 0 * ⟪N, W 0⟫ + y 1 * ⟪N, W 1⟫ + y 2 * ⟪N, W 2⟫ = 0) ∧ (j ∉ S → y 0 * ⟪N, W 0⟫ + y 1 * ⟪N, W 1⟫ + y 2 * ⟪N, W 2⟫ < 0) := by
    intro N S hS i hi j y hy
    have k : ⟪N, pts p q j - pts p q i⟫ = y 0 * ⟪N, W 0⟫ + y 1 * ⟪N, W 1⟫ + y 2 * ⟪N, W 2⟫ := by
      rw [F.sub i j, inner_comb3, hy 0, hy 1, hy 2]
    exact ⟨fun hj => k ▸ inner_eq hS hi hj, fun hj => k ▸ inner_lt hS hi hj⟩
  have G1 := (val2 _ _ H.g0 0 (by decide) 1 ![-1, 1, 0] (fun k => by fin_cases k <;> simp)).2 (by decide)
  have G4 := (val2 _ _ H.g0 0 (by decide) 4 ![d - 1, 0, e] (fun k => by fin_cases k <;> simp)).1 (by decide)
  have G5 := (val2 _ _ H.g0 0 (by decide) 5 ![e20 - 1, e21, 0] (fun k => by fin_cases k <;> simp)).1 (by decide)
  have K0 := (val2 _ _ H.g1 1 (by decide) 0 ![1, -1, 0] (fun k => by fin_cases k <;> simp)).2 (by decide)
  have K3 := (val2 _ _ H.g1 1 (by decide) 3 ![0, a - 1, b] (fun k => by fin_cases k <;> simp)).1 (by decide)
  have K5 := (val2 _ _ H.g1 1 (by decide) 5 ![e20, e21 - 1, 0] (fun k => by fin_cases k <;> simp)).1 (by decide)
  have L0 := (val2 _ _ H.g2 2 (by decide) 0 ![1, 0, -1] (fun k => by fin_cases k <;> simp)).2 (by decide)
  have L3 := (val2 _ _ H.g2 2 (by decide) 3 ![0, a, b - 1] (fun k => by fin_cases k <;> simp)).1 (by decide)
  have L4 := (val2 _ _ H.g2 2 (by decide) 4 ![d, 0, e - 1] (fun k => by fin_cases k <;> simp)).1 (by decide)
  have M0 := (val2 _ _ hm 3 (by decide) 0 ![1, -a, -b] (fun k => by fin_cases k <;> simp)).2 (by decide)
  have M1 := (val2 _ _ hm 3 (by decide) 1 ![0, 1 - a, -b] (fun k => by fin_cases k <;> simp)).2 (by decide)
  have M2 := (val2 _ _ hm 3 (by decide) 2 ![0, -a, 1 - b] (fun k => by fin_cases k <;> simp)).2 (by decide)
  have M4 := (val2 _ _ hm 3 (by decide) 4 ![d, -a, e - b] (fun k => by fin_cases k <;> simp)).1 (by decide)
  have M5 := (val2 _ _ hm 3 (by decide) 5 ![e20, e21 - a, -b] (fun k => by fin_cases k <;> simp)).1 (by decide)
  have X := F.sub 2 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at G1 G4 G5 K0 K3 K5 L0 L3 L4 M0 M1 M2 M4 M5
  have gv' : ∀ (N : ℝ³) (y : Fin 3 → ℝ), ⟪N, comb3 W y⟫ = y 0 * ⟪N, W 0⟫ + y 1 * ⟪N, W 1⟫ + y 2 * ⟪N, W 2⟫ := fun N y => inner_comb3 N W y
  have xk : ⟪g 0, pts p q 3 - pts p q 2⟫ = n 0 0 * q 0 0 + n 0 1 * q 0 1 + n 0 2 * q 0 2 - n 0 2 := by
    have e3 : pts p q 3 - pts p q 2 = q 0 0 • p 0 + q 0 1 • p 1 + q 0 2 • p 2 - p 2 := by
      change ∑ j, q 0 j • p j - p 2 = _
      rw [Fin.sum_univ_three]
    have g00 := (gn 0).1
    have g01 := (gn 0).2.1
    have g02 := (gn 0).2.2
    rw [x0] at g00; rw [x1] at g01; rw [x2] at g02
    rw [e3, inner_sub_right, comb, g00, g01, g02]; ring
  have xk' : ⟪g 0, pts p q 3 - pts p q 2⟫ = a * ⟪g 0, W 1⟫ + (b - 1) * ⟪g 0, W 2⟫ := by
    rw [X, gv']; simp
  generalize ha0 : ⟪g 0, W 0⟫ = a0 at *
  generalize ha1 : ⟪g 0, W 1⟫ = a1' at *
  generalize ha2 : ⟪g 0, W 2⟫ = a2 at *
  generalize hb0 : ⟪g 1, W 0⟫ = y0 at *
  generalize hb1 : ⟪g 1, W 1⟫ = y1 at *
  generalize hb2 : ⟪g 1, W 2⟫ = y2 at *
  generalize hl0 : ⟪g 2, W 0⟫ = z0 at *
  generalize hl1 : ⟪g 2, W 1⟫ = z1 at *
  generalize hl2 : ⟪g 2, W 2⟫ = z2 at *
  generalize hm0 : ⟪m, W 0⟫ = m0 at *
  generalize hm1 : ⟪m, W 1⟫ = m1 at *
  generalize hm2 : ⟪m, W 2⟫ = m2 at *
  have a2e : a2 = a0 * κ := by
    refine mul_left_cancel₀ e0.ne' ?_
    linear_combination G4 - a0 * hk
  have a1e : a1' = a0 * l := by
    refine mul_left_cancel₀ r0'.ne' ?_
    linear_combination G5 - a0 * hl
  have a0p : 0 < a0 := by
    have : 0 < a0 * (1 - l) := by linarith
    exact pos_of_mul_pos_left this (by linarith)
  have y2e : y2 = -(y1 * τ) := by
    refine mul_left_cancel₀ b0.ne' ?_
    linear_combination K3 + y1 * hτ
  have y0e : y0 = y1 * α := by
    refine mul_left_cancel₀ p0.ne' ?_
    linear_combination K5 - y1 * hα
  have y1p : 0 < y1 := by
    have : 0 < y1 * (1 - α) := by linarith
    exact pos_of_mul_pos_left this (by linarith)
  have z1e : z1 = z2 * w := by
    refine mul_left_cancel₀ ap.ne' ?_
    linear_combination L3 - z2 * hw
  have z0e : z0 = z2 * vv := by
    refine mul_left_cancel₀ d0.ne' ?_
    linear_combination L4 - z2 * hv
  have z2p : 0 < z2 := by
    have : 0 < z2 * (1 - vv) := by linarith
    exact pos_of_mul_pos_left this (by linarith)
  obtain ⟨u, hu⟩ : ∃ u, u = a * m1 + b * m2 := ⟨_, rfl⟩
  have u1 : 0 < u - m1 := by linarith
  have u2 : 0 < u - m2 := by linarith
  have um0 : 0 < u - m0 := by linarith
  have up : 0 < u := by
    have : 0 < u * (a + b - 1) := by
      have k : u * (a + b - 1) = a * (u - m1) + b * (u - m2) := by linear_combination -hu
      exact k ▸ add_pos (mul_pos ap u1) (mul_pos b0 u2)
    exact pos_of_mul_pos_left this (by linarith)
  have E1 : d * m0 + e * m2 = u := by linear_combination M4 - hu
  have E2 : e20 * m0 + e21 * m1 = u := by linear_combination M5 - hu
  have mw : w * m2 < m1 := by
    have h1 : b * m2 < b * u := mul_lt_mul_of_pos_left (by linarith) b0
    have h2 : a * (w * u) < a * m1 := by
      have k : a * (w * u) = u - b * u := by linear_combination u * hw
      linarith
    have h3 : w * u < m1 := lt_of_mul_lt_mul_left h2 ap.le
    exact (mul_lt_mul_of_pos_left (show m2 < u by linarith) w0).trans h3
  have m2p : 0 < m2 := by
    have h : d * m0 < d * u := mul_lt_mul_of_pos_left (by linarith) d0
    have h' : 0 < u * (1 - d) := mul_pos up (by linarith)
    exact pos_of_mul_pos_right (show 0 < e * m2 by linarith) e0.le
  have m0p : 0 < m0 := by
    have h : e * m2 < e * u := mul_lt_mul_of_pos_left (by linarith) e0
    have h' : 0 < u * (1 - e) := mul_pos up (by linarith)
    exact pos_of_mul_pos_right (show 0 < d * m0 by linarith) d0.le
  have m1p : 0 < m1 := (mul_pos w0 m2p).trans mw
  have mr : m1 * (a * e20 + d * e21 - a * d) = m2 * (e20 * e + b * d - b * e20) := by
    linear_combination d * E2 - e20 * E1 + (d - e20) * hu
  have mden : 0 < e20 * e + b * d - b * e20 := by
    have k : u * (e20 * e + b * d - b * e20) = m1 * (a * e20 * e + b * d * e21) := by
      linear_combination (e20 * e + b * d - b * e20) * hu - b * mr
    have : 0 < m1 * (a * e20 * e + b * d * e21) :=
      mul_pos m1p (add_pos (mul_pos (mul_pos ap p0) e0) (mul_pos (mul_pos b0 d0) r0'))
    exact pos_of_mul_pos_right (k ▸ this) up.le
  refine ⟨W, -(K • z), a0, y1, z2, m0, m1, m2, ⟨F, H, hDx, hm, nm, a1, b0, d0, e0, p0, r0', b1', d1, e1, p1, r1, ds1, ds2, c0p, c1p, c2p, Kp, Kc, hw, hl, hk, hα, hv, hτ,
    a0p, y1p, z2p, m0p, m1p, m2p, mw, mr, mden, tv, fv, fun y => ?_, fun y => ?_⟩, ?_⟩
  · rw [gv', gv', gv', ha0, ha1, ha2, hb0, hb1, hb2, hl0, hl1, hl2, a1e, a2e, y0e, y2e, z0e, z1e]
    exact ⟨by ring, by ring, by ring⟩
  · rw [gv', hm0, hm1, hm2]; ring
  · rw [← xk, xk', a1e, a2e]; ring

/-- **Reduction to the frame.** `i`, `j`, `k` can be any numbering. -/
theorem of_ctx {p : Fin 3 → ℝ³} {q b : Fin 3 → Fin 3 → ℝ} {c H : Fin 3 → ℝ} (hp : LinearIndependent ℝ p) (hS : HasFacesAroundTheTip q b c)
    (hh : ∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) (hc : ∑ l, c l < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a b' d e e20 e21 K w l κ α vv τ : ℝ} (E01 : q i j - c j * (∑ n, q i n - 1) = a) (E02 : q i k - c k * (∑ n, q i n - 1) = b')
    (E10 : q j i - c i * (∑ n, q j n - 1) = d) (E12 : q j k - c k * (∑ n, q j n - 1) = e) (E20 : q k i - c i * (∑ n, q k n - 1) = e20)
    (E21 : q k j - c j * (∑ n, q k n - 1) = e21) (a1 : 1 ≤ a) (b1' : b' < 1) (d1 : d < 1) (e1 : e < 1) (p1 : e20 < 1) (r1 : e21 < 1)
    (hK : (1 - (c i + c j + c k))⁻¹ = K) (ew : (1 - b') / a = w) (el : (1 - e20) / e21 = l) (ek : (1 - d) / e = κ) (eα : (1 - e21) / e20 = α)
    (ev : (1 - e) / d = vv) (eτ : (a - 1) / b' = τ)
    (main : ∀ (x : Fin 7 → ℝ³) (W : Fin 3 → ℝ³) (P0 : ℝ³) (q' : Fin 3 → Fin 3 → ℝ) (T F G : Fin 3 → ℝ³) (m : ℝ³) (a0 b1 l2 m0 m1 m2 : ℝ),
      Ctx x W P0 q' T F G m a b' d e e20 e21 (c i) (c j) (c k) K w l κ α vv τ a0 b1 l2 m0 m1 m2 →
      a0 * (a * l + κ * (b' - 1)) = (∑ n, b i n * q i n) - b i k → ¬ IsLocallyRupert (Finset.univ.image x) → False) :
    IsLocallyRupert (tipAndTwoTriangles p q) := by
  have S := shape_of hS
  obtain ⟨π, rfl, rfl, rfl⟩ := exists_perm hij hjk hik
  have E : ∀ l m : Fin 3, SixVertices.coef (fun x y => q (π x) (π y)) (c ∘ π) l m = q (π l) (π m) - c (π m) * (∑ n, q (π l) n - 1) := fun l m => by
    change q (π l) (π m) - c (π m) * (∑ n, q (π l) (π n) - 1) = _
    rw [Equiv.sum_comp π fun n => q (π l) n]
  have hc' : c (π 0) + c (π 1) + c (π 2) < 1 := by
    have h := (Equiv.sum_comp π c).trans_lt hc
    rwa [Fin.sum_univ_three] at h
  rw [← points_perm p q π]
  refine of_det_pos (fun p => LinearIndependent ℝ p) (fun p hp => ?_) (fun p' hp' hD => ?_) (hp.comp _ π.injective) (hp.comp _ π.injective)
  · have : (fun i => -p i) = (fun _ : Fin 3 => (-1 : ℝˣ)) • p := by
      funext i; simp [Pi.smul_apply', Units.smul_def]
    rw [this]; exact hp.units_smul _
  by_contra hN
  rw [← image_pts] at hN
  obtain ⟨t, f, g, m, M⟩ := exists_model (h := H ∘ π) (Shape.perm S π)
    (fun l => ⟨(hh _).1, by rw [← (hh (π l)).2]; exact Equiv.sum_comp π fun j => H j * q (π l) j⟩) hD
  obtain ⟨W, P0, a0, b1, l2, m0, m1, m2, C, hx⟩ := exists_ctx M hD hc' (K := K) (w := w) (l := l) (κ := κ) (α := α) (vv := vv) (τ := τ)
    ((E 0 1).trans E01) ((E 0 2).trans E02) ((E 1 0).trans E10) ((E 1 2).trans E12) ((E 2 0).trans E20) ((E 2 1).trans E21)
    a1 b1' d1 e1 p1 r1 hK ew el ek eα ev eτ
  refine main _ W P0 _ t f g m a0 b1 l2 m0 m1 m2 C (hx.trans ?_) hN
  have s := Equiv.sum_comp π fun n => b (π 0) n * q (π 0) n
  rw [Fin.sum_univ_three] at s
  rw [← s]

/-- The bound `s ≤ c j / (1 - c i - c k)` in the frame. -/
theorem frac {ci cj ck s K : ℝ} (hc : ci + cj + ck < 1) (cj0 : 0 < cj) (hK : (1 - (ci + cj + ck))⁻¹ = K) (h : s ≤ cj / (1 - ci - ck)) : s * (1 + cj * K) ≤ cj * K := by
  have D : 0 < 1 - (ci + cj + ck) := by linarith
  have K0 : 0 ≤ K := hK ▸ (inv_pos.2 D).le
  have Kc : K * (1 - (ci + cj + ck)) = 1 := by rw [← hK]; exact inv_mul_cancel₀ D.ne'
  rw [le_div_iff₀ (by linarith)] at h
  have := mul_le_mul_of_nonneg_left h K0
  have e : K * (s * (1 - ci - ck)) = s * (1 + cj * K) := by linear_combination s * Kc
  linarith

/-! ## The statements, for every numbering -/

theorem _root_.MinimalityExtra.locallyRupertForOneLargeEntryByTheTestForPositiveVolume : LocallyRupertForOneLargeEntryByTheTestForPositiveVolume := by
  intro p q b c H hp hS hh hc i j k hij hjk hik e h01 h02 h10 h12 h20 h21 w l κ lam wl test
  have S := shape_of hS
  have hc3 : c i + c j + c k < 1 := by
    obtain ⟨π, rfl, rfl, rfl⟩ := exists_perm hij hjk hik
    have h := (Equiv.sum_comp π c).trans_lt hc
    rwa [Fin.sum_univ_three] at h
  refine of_ctx hp hS hh hc hij hjk hik (a := e i j) (b' := e i k) (d := e j i) (e := e j k) (e20 := e k i) (e21 := e k j) (w := w) (l := l) (κ := κ)
    rfl rfl rfl rfl rfl rfl h01 h02 h10 h12 h20 h21 rfl rfl rfl rfl rfl rfl rfl (fun x W P0 q' T F G m a0 b1 l2 m0 m1 m2 C hx hN => ?_)
  have c0 := C.c0p
  have c1 := C.c1p
  have c2 := C.c2p
  have w0 : 0 < w := div_pos (sub_pos.2 h02) (zero_lt_one.trans_le h01)
  have l0 : 0 < l := div_pos (sub_pos.2 h20) C.r0
  have κ0 : 0 < κ := div_pos (sub_pos.2 h10) C.e0
  have h0 : 0 < (e i j * e k i + e j i * e k j - e i j * e j i) / (e k i * e j k + e i k * e j i - e i k * e k i) := by
    refine div_pos (pos_of_mul_pos_right (show 0 < m1 * (e i j * e k i + e j i * e k j - e i j * e j i) by rw [C.mr]; exact mul_pos C.m2p C.mden) C.m1p.le) C.mden
  have lam0 : 0 < lam := lt_min (div_pos c1 (by linarith)) (lt_min (div_pos κ0 l0) h0)
  have lc : lam * (1 + c j * (1 - (c i + c j + c k))⁻¹) ≤ c j * (1 - (c i + c j + c k))⁻¹ := frac hc3 c1 rfl (min_le_left _ _)
  have lk : lam * l ≤ κ := (le_div_iff₀ l0).1 ((min_le_right _ _).trans (min_le_left _ _))
  have lm : lam * m1 ≤ m2 := by
    have h := (le_div_iff₀ C.mden).1 ((min_le_right _ _).trans (min_le_right _ _) : lam ≤ _)
    have h' := mul_le_mul_of_nonneg_left h C.m1p.le
    refine le_of_mul_le_mul_right ?_ C.mden
    have kk := C.mr
    calc lam * m1 * _ = m1 * (lam * (e k i * e j k + e i k * e j i - e i k * e k i)) := by ring
      _ ≤ _ := h'
      _ = _ := kk
  exact C.testP hN wl lam0.le lc lk lm test
theorem _root_.MinimalityExtra.locallyRupertForOneLargeEntryWithVolumeZero : LocallyRupertForOneLargeEntryWithVolumeZero := by
  intro p q b c H hp hS hh hc i j k hij hjk hik e h01 h02 h10 h12 h20 h21 w l wl
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 - e j i) / e j k := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = min (c j / (1 - c i - c k)) (min (κ / l) ((e i j * e k i + e j i * e k j - e i j * e j i) / (e k i * e j k + e i k * e j i - e i k * e k i))) := ⟨_, rfl⟩
  have S := shape_of hS
  have hc3 : c i + c j + c k < 1 := by
    obtain ⟨π, rfl, rfl, rfl⟩ := exists_perm hij hjk hik
    have h := (Equiv.sum_comp π c).trans_lt hc
    rwa [Fin.sum_univ_three] at h
  refine of_ctx hp hS hh hc hij hjk hik (a := e i j) (b' := e i k) (d := e j i) (e := e j k) (e20 := e k i) (e21 := e k j) (w := w) (l := l) (κ := κ)
    rfl rfl rfl rfl rfl rfl h01 h02 h10 h12 h20 h21 rfl rfl rfl hκ.symm rfl rfl rfl (fun x W P0 q' T F G m a0 b1 l2 m0 m1 m2 C hx hN => ?_)
  have c0 := C.c0p
  have c1 := C.c1p
  have c2 := C.c2p
  have w0 : 0 < w := div_pos (sub_pos.2 h02) (zero_lt_one.trans_le h01)
  have l0 : 0 < l := div_pos (sub_pos.2 h20) C.r0
  have κ0 : 0 < κ := hκ ▸ div_pos (sub_pos.2 h10) C.e0
  have h0 : 0 < (e i j * e k i + e j i * e k j - e i j * e j i) / (e k i * e j k + e i k * e j i - e i k * e k i) := by
    refine div_pos (pos_of_mul_pos_right (show 0 < m1 * (e i j * e k i + e j i * e k j - e i j * e j i) by rw [C.mr]; exact mul_pos C.m2p C.mden) C.m1p.le) C.mden
  have lam0 : 0 < lam := hlam ▸ lt_min (div_pos c1 (by linarith)) (lt_min (div_pos κ0 l0) h0)
  have lc : lam * (1 + c j * (1 - (c i + c j + c k))⁻¹) ≤ c j * (1 - (c i + c j + c k))⁻¹ := frac hc3 c1 rfl (hlam ▸ min_le_left _ _)
  have lk : lam * l ≤ κ := (le_div_iff₀ l0).1 (hlam ▸ (min_le_right _ _).trans (min_le_left _ _))
  have lm : lam * m1 ≤ m2 := by
    have h := (le_div_iff₀ C.mden).1 (hlam ▸ (min_le_right _ _).trans (min_le_right _ _) : lam ≤ _)
    have h' := mul_le_mul_of_nonneg_left h C.m1p.le
    refine le_of_mul_le_mul_right ?_ C.mden
    have kk := C.mr
    calc lam * m1 * _ = m1 * (lam * (e k i * e j k + e i k * e j i - e i k * e k i)) := by ring
      _ ≤ _ := h'
      _ = _ := kk
  have l1 : l < 1 := by
    rw [div_lt_one C.r0]; linarith [C.s2]
  refine C.testP hN wl.le lam0.le lc lk lm ?_
  rw [← wl, sub_self, zero_div, mul_zero]
  refine mul_pos (mul_pos lam0 w0) (sub_pos.2 ?_)
  rw [lt_div_iff₀ (wl ▸ l0)]; linarith
theorem _root_.MinimalityExtra.locallyRupertForOneLargeEntryByTheTestForNegativeVolume : LocallyRupertForOneLargeEntryByTheTestForNegativeVolume := by
  intro p q b c H hp hS hh hc i j k hij hjk hik e h01 h02 h10 h12 h20 h21 w l κ lam α v ρ σ θ M N A B C' P lw test
  have S := shape_of hS
  have hc3 : c i + c j + c k < 1 := by
    obtain ⟨π, rfl, rfl, rfl⟩ := exists_perm hij hjk hik
    have h := (Equiv.sum_comp π c).trans_lt hc
    rwa [Fin.sum_univ_three] at h
  refine of_ctx hp hS hh hc hij hjk hik (a := e i j) (b' := e i k) (d := e j i) (e := e j k) (e20 := e k i) (e21 := e k j) (w := w) (l := l) (κ := κ)
    rfl rfl rfl rfl rfl rfl h01 h02 h10 h12 h20 h21 rfl rfl rfl rfl rfl rfl rfl (fun x W P0 q' T F G m a0 b1 l2 m0 m1 m2 C hx hN => ?_)
  have c0 := C.c0p
  have c1 := C.c1p
  have c2 := C.c2p
  have w0 : 0 < w := div_pos (sub_pos.2 h02) (zero_lt_one.trans_le h01)
  have l0 : 0 < l := div_pos (sub_pos.2 h20) C.r0
  have κ0 : 0 < κ := div_pos (sub_pos.2 h10) C.e0
  have h0 : 0 < (e i j * e k i + e j i * e k j - e i j * e j i) / (e k i * e j k + e i k * e j i - e i k * e k i) := by
    refine div_pos (pos_of_mul_pos_right (show 0 < m1 * (e i j * e k i + e j i * e k j - e i j * e j i) by rw [C.mr]; exact mul_pos C.m2p C.mden) C.m1p.le) C.mden
  have lam0 : 0 < lam := lt_min (div_pos c1 (by linarith)) (lt_min (div_pos κ0 l0) h0)
  have lc : lam * (1 + c j * (1 - (c i + c j + c k))⁻¹) ≤ c j * (1 - (c i + c j + c k))⁻¹ := frac hc3 c1 rfl (min_le_left _ _)
  have lk : lam * l ≤ κ := (le_div_iff₀ l0).1 ((min_le_right _ _).trans (min_le_left _ _))
  have lm : lam * m1 ≤ m2 := by
    have h := (le_div_iff₀ C.mden).1 ((min_le_right _ _).trans (min_le_right _ _) : lam ≤ _)
    have h' := mul_le_mul_of_nonneg_left h C.m1p.le
    refine le_of_mul_le_mul_right ?_ C.mden
    have kk := C.mr
    calc lam * m1 * _ = m1 * (lam * (e k i * e j k + e i k * e j i - e i k * e k i)) := by ring
      _ ≤ _ := h'
      _ = _ := kk
  have l1 : l < 1 := by
    rw [div_lt_one C.r0]; linarith [C.s2]
  have α0 : 0 < α := div_pos (sub_pos.2 h21) C.p0
  have v0 : 0 < v := div_pos (sub_pos.2 h12) C.d0
  have σ0 : 0 < σ := lt_min (div_pos c1 (by linarith)) (lt_min α0 (div_pos v0 w0))
  have θ0 : 0 < θ := lt_min (div_pos c2 (by linarith)) (lt_min w0 (div_pos l0 κ0))
  have σc : σ * (1 + c j * (1 - (c i + c j + c k))⁻¹) ≤ c j * (1 - (c i + c j + c k))⁻¹ := frac hc3 c1 rfl (min_le_left _ _)
  have θc : θ * (1 + c k * (1 - (c i + c j + c k))⁻¹) ≤ c k * (1 - (c i + c j + c k))⁻¹ := by
    refine frac (ci := c i) (ck := c j) (by linarith) c2 (by ring_nf) (min_le_left _ _)
  exact C.testN hN lw (σ := σ) (θ := θ) (lam := lam) (ρ := ρ) (N' := N) (M := M) (A := A) (B := B) (Cc := C') (Pm := P) σ0 σc
    ((min_le_right _ _).trans (min_le_left _ _)) ((le_div_iff₀ w0).1 ((min_le_right _ _).trans (min_le_right _ _)))
    θ0.le ((min_le_right _ _).trans (min_le_left _ _)) θc ((le_div_iff₀ κ0).1 ((min_le_right _ _).trans (min_le_right _ _)))
    lam0.le lc lk lm rfl rfl rfl rfl rfl rfl rfl test
theorem _root_.MinimalityExtra.locallyRupertForOneLargeEntryWithAFarVertex : LocallyRupertForOneLargeEntryWithAFarVertex := by
  intro p q b c H hp hS hh hc i j k hij hjk hik e h01 h02 h10 h12 h20 h21 w l q1 far lw
  have S := shape_of hS
  have hc3 : c i + c j + c k < 1 := by
    obtain ⟨π, rfl, rfl, rfl⟩ := exists_perm hij hjk hik
    have h := (Equiv.sum_comp π c).trans_lt hc
    rwa [Fin.sum_univ_three] at h
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 - e j i) / e j k := ⟨_, rfl⟩
  refine of_ctx hp hS hh hc hij hjk hik (a := e i j) (b' := e i k) (d := e j i) (e := e j k) (e20 := e k i) (e21 := e k j) (w := w) (l := l) (κ := κ)
    rfl rfl rfl rfl rfl rfl h01 h02 h10 h12 h20 h21 rfl rfl rfl hκ.symm rfl rfl rfl (fun x W P0 q' T F G m a0 b1 l2 m0 m1 m2 C hx hN => ?_)
  have κ0 : 0 < κ := hκ ▸ div_pos (sub_pos.2 h10) C.e0
  have hw : e i j * w = 1 - e i k := C.hw
  have wl : w * κ ≤ l := by
    have h : 0 ≤ a0 * (e i j * l + κ * (e i k - 1)) := hx ▸ sub_nonneg.2 far
    have h' := nonneg_of_mul_nonneg_right h C.a0p
    refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le h01)
    have k : e i j * (w * κ) = κ * (1 - e i k) := by rw [← hw]; ring
    linarith
  have wc : w * (1 + c k * (1 - (c i + c j + c k))⁻¹) ≤ c k * (1 - (c i + c j + c k))⁻¹ := by
    have Kc : (1 - (c i + c j + c k))⁻¹ * (1 - (c i + c j + c k)) = 1 := inv_mul_cancel₀ (by linarith)
    have ab : e i j + e i k - 1 = (1 - (c i + c j + c k)) * (∑ n, q i n - 1) := by
      have d : c i * (∑ n, q i n - 1) = q i i := S.diag i
      have s : ∑ n, q i n = q i i + q i j + q i k := sum_three hij hjk hik _
      change q i j - c j * (∑ n, q i n - 1) + (q i k - c k * (∑ n, q i n - 1)) - 1 = _
      linear_combination d - s
    have qk : q i k = e i k + c k * (∑ n, q i n - 1) := by
      change _ = q i k - c k * (∑ n, q i n - 1) + _; ring
    have h : e i j * (c k * (1 - (c i + c j + c k))⁻¹ * (1 - w) - w) = q i k - 1 := by
      linear_combination (-(c k * (1 - (c i + c j + c k))⁻¹) - 1) * hw + c k * (1 - (c i + c j + c k))⁻¹ * ab
        + c k * (∑ n, q i n - 1) * Kc - qk
    have := nonneg_of_mul_nonneg_right (h ▸ sub_nonneg.2 q1) (zero_lt_one.trans_le h01)
    linarith
  exact C.testS hN lw wl wc
/-! ## Examples -/

private theorem faces {q b : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} (pos : ∀ i j, 0 < q i j) (c_pos : ∀ i, 0 < c i)
    (diag : ∀ i, c i * (q i 0 + q i 1 + q i 2 - 1) = q i i) (off : ∀ i l, i ≠ l → c i * (q l 0 + q l 1 + q l 2 - 1) < q l i) (one : ∀ i, b i i = 1)
    (face : ∀ i l, i ≠ l → b i l < 1 ∧ b i 0 * q l 0 + b i 1 * q l 1 + b i 2 * q l 2 = 1) (below : ∀ i, b i 0 * q i 0 + b i 1 * q i 1 + b i 2 * q i 2 < 1) :
    HasFacesAroundTheTip q b c :=
  ⟨pos, c_pos, by simpa only [Fin.sum_univ_three] using diag, by simpa only [Fin.sum_univ_three] using off, one, by simpa only [Fin.sum_univ_three] using face,
    by simpa only [Fin.sum_univ_three] using below⟩

/-- (P): `e 0 1 = 6/5` and `q 0 2 < 1`. -/
example (p : Fin 3 → ℝ³) (hp : LinearIndependent ℝ p) : IsLocallyRupert (tipAndTwoTriangles p ![![3/50, 9/5, 23/50], ![73/100, 3/10, 63/100], ![18/25, 7/10, 1/50]]) := by
  have S : HasFacesAroundTheTip ![![3/50, 9/5, 23/50], ![73/100, 3/10, 63/100], ![18/25, 7/10, 1/50]] ![![1, 57/145, 7/29], ![7/15, 1, -9/5], ![7/18, 31/108, 1]] ![1/22, 5/11, 1/22] :=
    faces (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
      (by intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num) (by intro i; fin_cases i <;> rfl)
      (by intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num) (by intro i; fin_cases i <;> norm_num)
  refine MinimalityExtra.locallyRupertForOneLargeEntryByTheTestForPositiveVolume p _ _ _ ![385/409, 185/409, 115/409] hp S ?_ ?_ 0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  all_goals norm_num [Fin.sum_univ_three, min_def, max_def]

/-- Volume `0`. -/
example (p : Fin 3 → ℝ³) (hp : LinearIndependent ℝ p) : IsLocallyRupert (tipAndTwoTriangles p ![![2/15, 37/30, 3/10], ![13/15, 1/24, 37/40], ![5/6, 37/120, 1/40]]) := by
  have S : HasFacesAroundTheTip ![![2/15, 37/30, 3/10], ![13/15, 1/24, 37/40], ![5/6, 37/120, 1/40]] ![![1, 181/341, 41/341], ![32/37, 1, -43/37], ![19/319, 179/319, 1]] ![1/5, 1/20, 3/20] :=
    faces (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
      (by intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num) (by intro i; fin_cases i <;> rfl)
      (by intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num) (by intro i; fin_cases i <;> norm_num)
  refine MinimalityExtra.locallyRupertForOneLargeEntryWithVolumeZero p _ _ _ ![1087/1147, 767/1147, 187/1147] hp S ?_ ?_ 0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  all_goals norm_num [Fin.sum_univ_three, min_def, max_def]

/-- (N), the first inequality. -/
example (p : Fin 3 → ℝ³) (hp : LinearIndependent ℝ p) : IsLocallyRupert (tipAndTwoTriangles p ![![7/50, 48/25, 17/50], ![47/50, 3/25, 17/50], ![9/10, 1, 1/10]]) := by
  have S : HasFacesAroundTheTip ![![7/50, 48/25, 17/50], ![47/50, 3/25, 17/50], ![9/10, 1, 1/10]] ![![1, 7/82, 6/41], ![23/73, 1, -207/73], ![99/149, 44/149, 1]] ![1/10, 3/10, 1/10] :=
    faces (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
      (by intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num) (by intro i; fin_cases i <;> rfl)
      (by intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num) (by intro i; fin_cases i <;> norm_num)
  refine MinimalityExtra.locallyRupertForOneLargeEntryByTheTestForNegativeVolume p _ _ _ ![108/161, 48/161, 158/161] hp S ?_ ?_ 0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  case refine_10 =>
    refine .inl ?_
    norm_num [Fin.sum_univ_three, min_def, max_def]
  all_goals norm_num [Fin.sum_univ_three, min_def, max_def]

/-- (N), the second inequality. -/
example (p : Fin 3 → ℝ³) (hp : LinearIndependent ℝ p) : IsLocallyRupert (tipAndTwoTriangles p ![![12/55, 89/55, 34/55], ![29/55, 3/110, 69/110], ![111/110, 67/110, 6/55]]) := by
  have S : HasFacesAroundTheTip ![![12/55, 89/55, 34/55], ![29/55, 3/110, 69/110], ![111/110, 67/110, 6/55]] ![![1, -21/139, 317/417], ![17/33, 1, -13/11], ![163/233, 33/233, 1]] ![3/20, 3/20, 3/20] :=
    faces (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
      (by intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num) (by intro i; fin_cases i <;> rfl)
      (by intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num) (by intro i; fin_cases i <;> norm_num)
  refine MinimalityExtra.locallyRupertForOneLargeEntryByTheTestForNegativeVolume p _ _ _ ![901/1133, 181/1133, 1041/1133] hp S ?_ ?_ 0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  case refine_10 =>
    refine .inr (.inl ?_)
    norm_num [Fin.sum_univ_three, min_def, max_def]
  all_goals norm_num [Fin.sum_univ_three, min_def, max_def]

/-- (N), the third inequality. -/
example (p : Fin 3 → ℝ³) (hp : LinearIndependent ℝ p) : IsLocallyRupert (tipAndTwoTriangles p ![![3/20, 27/20, 1/2], ![41/50, 3/25, 43/50], ![18/25, 23/25, 4/25]]) := by
  have S : HasFacesAroundTheTip ![![3/20, 27/20, 1/2], ![41/50, 3/25, 43/50], ![18/25, 23/25, 4/25]] ![![1, 53/193, 33/193], ![2/7, 1, -11/14], ![43/363, 389/1089, 1]] ![3/20, 3/20, 1/5] :=
    faces (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
      (by intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num) (by intro i; fin_cases i <;> rfl)
      (by intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num) (by intro i; fin_cases i <;> norm_num)
  refine MinimalityExtra.locallyRupertForOneLargeEntryByTheTestForNegativeVolume p _ _ _ ![573/877, 433/877, 413/877] hp S ?_ ?_ 0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  case refine_10 =>
    refine .inr (.inr ?_)
    norm_num [Fin.sum_univ_three, min_def, max_def]
  all_goals norm_num [Fin.sum_univ_three, min_def, max_def]

/-- `q 0 2 ≥ 1` and the vertex `A 0` not behind. -/
example (p : Fin 3 → ℝ³) (hp : LinearIndependent ℝ p) : IsLocallyRupert (tipAndTwoTriangles p ![![9/100, 137/100, 67/50], ![49/50, 6/25, 69/50], ![49/50, 57/50, 12/25]]) := by
  have S : HasFacesAroundTheTip ![![9/100, 137/100, 67/50], ![49/50, 6/25, 69/50], ![49/50, 57/50, 12/25]] ![![1, 1/81, 1/81], ![-1/127, 1, -35/127], ![-439/1321, -299/1321, 1]] ![1/20, 3/20, 3/10] :=
    faces (by intro i j; fin_cases i <;> fin_cases j <;> norm_num) (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
      (by intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num) (by intro i; fin_cases i <;> rfl)
      (by intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num) (by intro i; fin_cases i <;> norm_num)
  refine MinimalityExtra.locallyRupertForOneLargeEntryWithAFarVertex p _ _ _ ![109/251, 89/251, 89/251] hp S ?_ ?_ 0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]
  all_goals norm_num [Fin.sum_univ_three, min_def, max_def]

end MinimalityExtra.LargeEntryShapeTests
