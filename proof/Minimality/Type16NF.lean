module

public import Minimality.RimCert
public import Minimality.Type16

@[expose] public section

/-!
# Type 16: the normal form

The affine normal form of §19.0: `3 = 0`, `0 = e₁`, `5 = e₂`, `6 = e₃`, `2 = (a, b, 0)`,
`1 = (0, g, d)`, `4 = (p, q, r)`.  Rupertness is not affine-invariant, so the frame is kept:
`nfP o E₁ E₂ E₃ α β γ = o + α E₁ + β E₂ + γ E₃` with `o = x 3`, `E₁ = x 0 − x 3`,
`E₂ = x 5 − x 3`, `E₃ = x 6 − x 3`.  Every orientation test of the cover is a determinant of
differences of such points, hence the determinant of the coefficients times
`D = det3 E₁ E₂ E₃` (`det3_nfV`); depths are inner products, kept as they are (the paper's
"every metric").

* `NF16`: the normal form with the type inequalities of the table of §19.0 (all strict).
* `Type16.toNF`: every type-16 point set (`Type16`) has a normal form; each inequality is the
  sign of one facet function at one vertex.
* `NF16.sigma`: the normal form of `x ∘ σ`, `σ = (06)(12)` (`x ↔ z`,
  `(a, b, g, d, p, q, r) ↦ (d, g, b, a, r, q, p)`).
* **R1 and R2** (`NF16.R1`, `NF16.R2`; §19.0): the two never hold together
  (`NF16.not_R1_R2`: `(p + r) [B125] + a r R1 + d p R2 = 0`).
-/

namespace Minimality

open scoped RealInnerProductSpace
open Finset

/-! ### Frames -/

/-- A point `o + α E₁ + β E₂ + γ E₃` of the frame `o; E₁, E₂, E₃`. -/
def nfP (o E₁ E₂ E₃ : ℝ³) (α β γ : ℝ) : ℝ³ := o + α • E₁ + β • E₂ + γ • E₃

/-- A vector `α E₁ + β E₂ + γ E₃` of the frame. -/
def nfV (E₁ E₂ E₃ : ℝ³) (α β γ : ℝ) : ℝ³ := α • E₁ + β • E₂ + γ • E₃

/-- The determinant of a 3 × 3 matrix of coefficients (rows `(x, y, z)`). -/
def det3c (x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℝ) : ℝ :=
  x₁ * (y₂ * z₃ - z₂ * y₃) - y₁ * (x₂ * z₃ - z₂ * x₃) + z₁ * (x₂ * y₃ - y₂ * x₃)

theorem nfP_sub (o E₁ E₂ E₃ : ℝ³) (α β γ α' β' γ' : ℝ) :
    nfP o E₁ E₂ E₃ α β γ - nfP o E₁ E₂ E₃ α' β' γ' = nfV E₁ E₂ E₃ (α - α') (β - β') (γ - γ') := by
  simp only [nfP, nfV]; module

theorem det3_nfV (E₁ E₂ E₃ : ℝ³) (x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : ℝ) :
    det3 (nfV E₁ E₂ E₃ x₁ y₁ z₁) (nfV E₁ E₂ E₃ x₂ y₂ z₂) (nfV E₁ E₂ E₃ x₃ y₃ z₃) =
      det3c x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ * det3 E₁ E₂ E₃ := by
  simp only [nfV, det3c, det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem inner_nfV (E₁ E₂ E₃ u : ℝ³) (α β γ : ℝ) :
    ⟪nfV E₁ E₂ E₃ α β γ, u⟫ = α * ⟪E₁, u⟫ + β * ⟪E₂, u⟫ + γ * ⟪E₃, u⟫ := by
  simp only [nfV, inner_add_left, real_inner_smul_left]

theorem inner_nfV_right (E₁ E₂ E₃ u : ℝ³) (α β γ : ℝ) :
    ⟪u, nfV E₁ E₂ E₃ α β γ⟫ = α * ⟪u, E₁⟫ + β * ⟪u, E₂⟫ + γ * ⟪u, E₃⟫ := by
  simp only [nfV, inner_add_right, real_inner_smul_right]

/-- An affine function at a point of the frame. -/
theorem affine_nfP {f : ℝ³ → ℝ} {N : ℝ³} (hf : ∀ y z, f y - f z = ⟪N, y - z⟫)
    (o E₁ E₂ E₃ : ℝ³) (α β γ : ℝ) :
    f (nfP o E₁ E₂ E₃ α β γ) = f o + α * (f (o + E₁) - f o) + β * (f (o + E₂) - f o) +
      γ * (f (o + E₃) - f o) := by
  have h := hf (nfP o E₁ E₂ E₃ α β γ) o
  rw [hf, hf, hf, add_sub_cancel_left, add_sub_cancel_left, add_sub_cancel_left]
  rw [show nfP o E₁ E₂ E₃ α β γ - o = α • E₁ + β • E₂ + γ • E₃ by simp only [nfP]; abel,
    inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right] at h
  linarith

/-! ### The normal form -/

/-- **The normal form of type 16** (§19.0) in the frame `o; E₁, E₂, E₃` (`D ≠ 0`):
`x 3 = o`, `x 0 = o + E₁`, `x 5 = o + E₂`, `x 6 = o + E₃`, `x 2 = (a, b, 0)`,
`x 1 = (0, g, d)`, `x 4 = (p, q, r)`, with the type inequalities (each strict).  The names
follow the table of §19.0: `t046_5` is "5 beneath 046", and so on. -/
structure NF16 (x : Fin 7 → ℝ³) where
  o : ℝ³
  E₁ : ℝ³
  E₂ : ℝ³
  E₃ : ℝ³
  inj : Function.Injective x
  a : ℝ
  b : ℝ
  g : ℝ
  d : ℝ
  p : ℝ
  q : ℝ
  r : ℝ
  x0 : x 0 = nfP o E₁ E₂ E₃ 1 0 0
  x1 : x 1 = nfP o E₁ E₂ E₃ 0 g d
  x2 : x 2 = nfP o E₁ E₂ E₃ a b 0
  x3 : x 3 = nfP o E₁ E₂ E₃ 0 0 0
  x4 : x 4 = nfP o E₁ E₂ E₃ p q r
  x5 : x 5 = nfP o E₁ E₂ E₃ 0 1 0
  x6 : x 6 = nfP o E₁ E₂ E₃ 0 0 1
  hD : det3 E₁ E₂ E₃ ≠ 0
  ha : 0 < a
  hb : 0 < b
  hg : 0 < g
  hd : 0 < d
  hp : 0 < p
  hq : 0 < q
  hr : 0 < r
  hab : 0 < a + b - 1
  hgd : 0 < g + d - 1
  t046_5 : 0 < p + q + r - 1
  t0246 : 0 < b * (p + r - 1) - q * (a - 1)
  t0146 : 0 < g * (p + r - 1) - q * (d - 1)
  t024_1 : 0 < b * r + (a - 1) * r * g - d * ((a - 1) * q - b * (p - 1))
  t146_2 : 0 < g * p + (d - 1) * p * b - a * ((d - 1) * q - g * (r - 1))
  t245_6 : 0 < a * (q + r - 1) - (b - 1) * p
  t145_0 : 0 < d * (p + q - 1) - (g - 1) * r
  tB125 : 0 < a * d * (q - 1) - d * p * (b - 1) - a * r * (g - 1)

namespace NF16

variable {x : Fin 7 → ℝ³}

end NF16

/-! ### From the facets -/

/-- Coordinates of a point in a frame with `det3 E₁ E₂ E₃ ≠ 0` (Cramer). -/
theorem eq_nfP_cramer {o E₁ E₂ E₃ : ℝ³} (hD : det3 E₁ E₂ E₃ ≠ 0) (v : ℝ³) :
    v = nfP o E₁ E₂ E₃ (det3 (v - o) E₂ E₃ / det3 E₁ E₂ E₃)
      (det3 E₁ (v - o) E₃ / det3 E₁ E₂ E₃) (det3 E₁ E₂ (v - o) / det3 E₁ E₂ E₃) := by
  have hc := cramer E₁ E₂ E₃ (v - o)
  have : v - o = (det3 (v - o) E₂ E₃ / det3 E₁ E₂ E₃) • E₁ +
      (det3 E₁ (v - o) E₃ / det3 E₁ E₂ E₃) • E₂ + (det3 E₁ E₂ (v - o) / det3 E₁ E₂ E₃) • E₃ := by
    rw [div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, mul_smul,
      ← smul_add, ← smul_add, ← hc, smul_smul, inv_mul_cancel₀ hD, one_smul]
  simp only [nfP]
  rw [add_assoc, add_assoc, ← add_assoc (_ • E₁), ← this]; abel

/-- An affine function at a point given in the frame `x 3; x 0 − x 3, x 5 − x 3, x 6 − x 3`. -/
private theorem face_nf {x : Fin 7 → ℝ³} {S : Finset (Fin 7)} (F : Face16 x S) {v : ℝ³} {α β γ : ℝ}
    (h : v = nfP (x 3) (x 0 - x 3) (x 5 - x 3) (x 6 - x 3) α β γ) :
    F.f v = F.f (x 3) + α * (F.f (x 0) - F.f (x 3)) + β * (F.f (x 5) - F.f (x 3)) +
      γ * (F.f (x 6) - F.f (x 3)) := by
  rw [h, affine_nfP F.hN, add_sub_cancel, add_sub_cancel, add_sub_cancel]

/-- The facts of the normal form, for coordinates given abstractly: `x 2`, `x 1` lie on the
planes of `0235`, `1356`, and the type inequalities hold. -/
theorem Type16.nf_core {x : Fin 7 → ℝ³} (T : Type16 x) {a b γ₂ α₁ g d p q r : ℝ}
    (c2 : x 2 = nfP (x 3) (x 0 - x 3) (x 5 - x 3) (x 6 - x 3) a b γ₂)
    (c1 : x 1 = nfP (x 3) (x 0 - x 3) (x 5 - x 3) (x 6 - x 3) α₁ g d)
    (c4 : x 4 = nfP (x 3) (x 0 - x 3) (x 5 - x 3) (x 6 - x 3) p q r) :
    γ₂ = 0 ∧ α₁ = 0 ∧ 0 < a ∧ 0 < b ∧ 0 < g ∧ 0 < d ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧
      0 < a + b - 1 ∧ 0 < g + d - 1 ∧ 0 < p + q + r - 1 ∧
      0 < b * (p + r - 1) - q * (a - 1) ∧ 0 < g * (p + r - 1) - q * (d - 1) ∧
      0 < b * r + (a - 1) * r * g - d * ((a - 1) * q - b * (p - 1)) ∧
      0 < g * p + (d - 1) * p * b - a * ((d - 1) * q - g * (r - 1)) ∧
      0 < a * (q + r - 1) - (b - 1) * p ∧ 0 < d * (p + q - 1) - (g - 1) * r ∧
      0 < a * d * (q - 1) - d * p * (b - 1) - a * r * (g - 1) := by
  have fv : ∀ {S : Finset (Fin 7)} (F : Face16 x S),
      F.f (x 2) = F.f (x 3) + a * (F.f (x 0) - F.f (x 3)) + b * (F.f (x 5) - F.f (x 3)) +
        γ₂ * (F.f (x 6) - F.f (x 3)) ∧
      F.f (x 1) = F.f (x 3) + α₁ * (F.f (x 0) - F.f (x 3)) + g * (F.f (x 5) - F.f (x 3)) +
        d * (F.f (x 6) - F.f (x 3)) ∧
      F.f (x 4) = F.f (x 3) + p * (F.f (x 0) - F.f (x 3)) + q * (F.f (x 5) - F.f (x 3)) +
        r * (F.f (x 6) - F.f (x 3)) :=
    fun F => ⟨face_nf F c2, face_nf F c1, face_nf F c4⟩
  -- `2` on `0235`, `1` on `1356`
  have hγ₂ : γ₂ = 0 := by
    have e := (fv T.q0235).1
    rw [T.q0235.zero 2 (by decide), T.q0235.zero 3 (by decide), T.q0235.zero 0 (by decide),
      T.q0235.zero 5 (by decide)] at e
    have n := (T.q0235.neg 6 (by decide)).ne
    have : γ₂ * T.q0235.f (x 6) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right n
  have hα₁ : α₁ = 0 := by
    have e := (fv T.q1356).2.1
    rw [T.q1356.zero 1 (by decide), T.q1356.zero 3 (by decide), T.q1356.zero 6 (by decide),
      T.q1356.zero 5 (by decide)] at e
    have n := (T.q1356.neg 0 (by decide)).ne
    have : α₁ * T.q1356.f (x 0) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right n
  subst hγ₂ hα₁
  have pos_of : ∀ {t F : ℝ}, t * F < 0 → F < 0 → 0 < t := fun h hF => by
    by_contra hc; push Not at hc; linarith [mul_nonneg_of_nonpos_of_nonpos hc hF.le]
  -- the facets through `3`
  obtain ⟨A2, A1, A4⟩ := fv T.q0235
  obtain ⟨B2, B1, B4⟩ := fv T.q1356
  obtain ⟨C2, C1, C4⟩ := fv T.t036
  rw [T.q0235.zero 0 (by decide), T.q0235.zero 3 (by decide), T.q0235.zero 5 (by decide)]
    at A1 A4
  rw [T.q1356.zero 5 (by decide), T.q1356.zero 3 (by decide), T.q1356.zero 6 (by decide)]
    at B2 B4
  rw [T.t036.zero 0 (by decide), T.t036.zero 3 (by decide), T.t036.zero 6 (by decide)] at C2 C1 C4
  have ha : 0 < a := pos_of (t := a) (F := T.q1356.f (x 0)) (by
    have := T.q1356.neg 2 (by decide); linarith) (T.q1356.neg 0 (by decide))
  have hb : 0 < b := pos_of (t := b) (F := T.t036.f (x 5)) (by
    have := T.t036.neg 2 (by decide); linarith) (T.t036.neg 5 (by decide))
  have hg : 0 < g := pos_of (t := g) (F := T.t036.f (x 5)) (by
    have := T.t036.neg 1 (by decide); linarith) (T.t036.neg 5 (by decide))
  have hd : 0 < d := pos_of (t := d) (F := T.q0235.f (x 6)) (by
    have := T.q0235.neg 1 (by decide); linarith) (T.q0235.neg 6 (by decide))
  have hp : 0 < p := pos_of (t := p) (F := T.q1356.f (x 0)) (by
    have := T.q1356.neg 4 (by decide); linarith) (T.q1356.neg 0 (by decide))
  have hq : 0 < q := pos_of (t := q) (F := T.t036.f (x 5)) (by
    have := T.t036.neg 4 (by decide); linarith) (T.t036.neg 5 (by decide))
  have hr : 0 < r := pos_of (t := r) (F := T.q0235.f (x 6)) (by
    have := T.q0235.neg 4 (by decide); linarith) (T.q0235.neg 6 (by decide))
  -- the triangles: `f (x 3) < 0`
  obtain ⟨G2, G1, G4⟩ := fv T.t024
  have G0 := T.t024.zero 0 (by decide); have G3 := T.t024.neg 3 (by decide)
  have G5 := T.t024.neg 5 (by decide); have G6 := T.t024.neg 6 (by decide)
  have G1' := T.t024.neg 1 (by decide)
  rw [T.t024.zero 2 (by decide), G0] at G2
  rw [T.t024.zero 4 (by decide), G0] at G4
  rw [G0] at G1
  obtain ⟨H2, H1, H4⟩ := fv T.t146
  have H6 := T.t146.zero 6 (by decide); have H3 := T.t146.neg 3 (by decide)
  have H5 := T.t146.neg 5 (by decide); have H0 := T.t146.neg 0 (by decide)
  have H2' := T.t146.neg 2 (by decide)
  rw [T.t146.zero 1 (by decide), H6] at H1
  rw [T.t146.zero 4 (by decide), H6] at H4
  rw [H6] at H2
  obtain ⟨-, -, I4⟩ := fv T.t046
  have I3 := T.t046.neg 3 (by decide); have I5 := T.t046.neg 5 (by decide)
  rw [T.t046.zero 4 (by decide), T.t046.zero 0 (by decide), T.t046.zero 6 (by decide)] at I4
  obtain ⟨J2, J1, J4⟩ := fv T.t245
  have J5 := T.t245.zero 5 (by decide); have J3 := T.t245.neg 3 (by decide)
  have J0 := T.t245.neg 0 (by decide); have J6 := T.t245.neg 6 (by decide)
  have J1' := T.t245.neg 1 (by decide)
  rw [T.t245.zero 2 (by decide), J5] at J2
  rw [T.t245.zero 4 (by decide), J5] at J4
  rw [J5] at J1
  obtain ⟨-, K1, K4⟩ := fv T.t145
  have K5 := T.t145.zero 5 (by decide); have K3 := T.t145.neg 3 (by decide)
  have K0 := T.t145.neg 0 (by decide); have K6 := T.t145.neg 6 (by decide)
  rw [T.t145.zero 1 (by decide), K5] at K1
  rw [T.t145.zero 4 (by decide), K5] at K4
  -- `b F5 = F3 (a + b − 1)`, `b r F6 = F3 [0246]`
  have g5 : b * T.t024.f (x 5) = T.t024.f (x 3) * (a + b - 1) := by linear_combination -G2
  have g6 : b * r * T.t024.f (x 6) = T.t024.f (x 3) * (b * (p + r - 1) - q * (a - 1)) := by
    linear_combination -b * G4 + q * G2
  have hab : 0 < a + b - 1 := pos_of (F := T.t024.f (x 3))
      (by linarith [g5, mul_neg_of_pos_of_neg hb G5]) G3
  have t0246 : 0 < b * (p + r - 1) - q * (a - 1) :=
    pos_of (F := T.t024.f (x 3)) (by linarith [g6, mul_neg_of_pos_of_neg (mul_pos hb hr) G6]) G3
  have t024_1 : 0 < b * r + (a - 1) * r * g - d * ((a - 1) * q - b * (p - 1)) := by
    have e : b * r * T.t024.f (x 1) =
        T.t024.f (x 3) * (b * r + (a - 1) * r * g - d * ((a - 1) * q - b * (p - 1))) := by
      linear_combination b * r * G1 + g * r * g5 + d * g6
    exact pos_of (F := T.t024.f (x 3)) (by linarith [e, mul_neg_of_pos_of_neg (mul_pos hb hr) G1'])
        G3
  have h5 : g * T.t146.f (x 5) = T.t146.f (x 3) * (g + d - 1) := by linear_combination -H1
  have h0 : p * g * T.t146.f (x 0) = T.t146.f (x 3) * (g * (p + r - 1) - q * (d - 1)) := by
    linear_combination -g * H4 + q * H1
  have hgd : 0 < g + d - 1 := pos_of (F := T.t146.f (x 3))
      (by linarith [h5, mul_neg_of_pos_of_neg hg H5]) H3
  have t0146 : 0 < g * (p + r - 1) - q * (d - 1) :=
    pos_of (F := T.t146.f (x 3)) (by linarith [h0, mul_neg_of_pos_of_neg (mul_pos hp hg) H0]) H3
  have t146_2 : 0 < g * p + (d - 1) * p * b - a * ((d - 1) * q - g * (r - 1)) := by
    have e : p * g * T.t146.f (x 2) =
        T.t146.f (x 3) * (g * p + (d - 1) * p * b - a * ((d - 1) * q - g * (r - 1))) := by
      linear_combination p * g * H2 + a * h0 + b * p * h5
    exact pos_of (F := T.t146.f (x 3)) (by linarith [e, mul_neg_of_pos_of_neg (mul_pos hp hg) H2'])
        H3
  have t046_5 : 0 < p + q + r - 1 := by
    have e : q * T.t046.f (x 5) = T.t046.f (x 3) * (p + q + r - 1) := by linear_combination -I4
    exact pos_of (F := T.t046.f (x 3)) (by linarith [e, mul_neg_of_pos_of_neg hq I5]) I3
  have j0 : a * T.t245.f (x 0) = T.t245.f (x 3) * (a + b - 1) := by linear_combination -J2
  have j6 : a * r * T.t245.f (x 6) = T.t245.f (x 3) * (a * (q + r - 1) - (b - 1) * p) := by
    linear_combination -a * J4 + p * J2
  have t245_6 : 0 < a * (q + r - 1) - (b - 1) * p :=
    pos_of (F := T.t245.f (x 3)) (by linarith [j6, mul_neg_of_pos_of_neg (mul_pos ha hr) J6]) J3
  have tB125 : 0 < a * d * (q - 1) - d * p * (b - 1) - a * r * (g - 1) := by
    have e : a * r * T.t245.f (x 1) =
        T.t245.f (x 3) * (a * d * (q - 1) - d * p * (b - 1) - a * r * (g - 1)) := by
      linear_combination a * r * J1 + d * j6
    exact pos_of (F := T.t245.f (x 3)) (by linarith [e, mul_neg_of_pos_of_neg (mul_pos ha hr) J1'])
        J3
  have k6 : d * T.t145.f (x 6) = T.t145.f (x 3) * (g + d - 1) := by linear_combination -K1
  have t145_0 : 0 < d * (p + q - 1) - (g - 1) * r := by
    have e : d * p * T.t145.f (x 0) = T.t145.f (x 3) * (d * (p + q - 1) - (g - 1) * r) := by
      linear_combination -d * K4 - r * k6
    exact pos_of (F := T.t145.f (x 3)) (by linarith [e, mul_neg_of_pos_of_neg (mul_pos hd hp) K0])
        K3
  exact ⟨rfl, rfl, ha, hb, hg, hd, hp, hq, hr, hab, hgd, t046_5, t0246, t0146, t024_1, t146_2,
    t245_6, t145_0, tB125⟩

/-- The frame determinant of type 16 is nonzero: the facets `1356`, `036`, `0235` each vanish on
three of the four points `3, 0, 5, 6`. -/
theorem Type16.det_ne {x : Fin 7 → ℝ³} (T : Type16 x) :
    det3 (x 0 - x 3) (x 5 - x 3) (x 6 - x 3) ≠ 0 := by
  refine det3_ne_zero_of_affine3 T.q1356.hN T.t036.hN T.q0235.hN (x 3) (x 0) (x 5) (x 6) ?_
  rw [T.q1356.zero 3 (by decide), T.q1356.zero 5 (by decide), T.q1356.zero 6 (by decide),
    T.t036.zero 3 (by decide), T.t036.zero 0 (by decide), T.t036.zero 6 (by decide),
    T.q0235.zero 3 (by decide), T.q0235.zero 0 (by decide), T.q0235.zero 5 (by decide)]
  have := mul_ne_zero (T.q1356.neg 0 (by decide)).ne
    (mul_ne_zero (T.t036.neg 5 (by decide)).ne (T.q0235.neg 6 (by decide)).ne)
  simp only [sub_zero, mul_zero, sub_self, zero_mul, add_zero]
  exact this

/-- **Every type-16 point set has a normal form** (§19.0).  The frame is `x 3; x 0 − x 3,
x 5 − x 3, x 6 − x 3` (a basis, `Type16.det_ne`); the coordinates of `x 2`, `x 1`, `x 4` are
Cramer ratios, `x 2`, `x 1` lie on the planes of `0235`, `1356`, and each type inequality is the
sign of a facet function at a vertex (`Type16.nf_core`). -/
noncomputable def Type16.toNF {x : Fin 7 → ℝ³} (T : Type16 x) : NF16 x :=
  let D := det3 (x 0 - x 3) (x 5 - x 3) (x 6 - x 3)
  have c2 := eq_nfP_cramer (o := x 3) T.det_ne (x 2)
  have c1 := eq_nfP_cramer (o := x 3) T.det_ne (x 1)
  have c4 := eq_nfP_cramer (o := x 3) T.det_ne (x 4)
  have H := T.nf_core c2 c1 c4
  { o := x 3, E₁ := x 0 - x 3, E₂ := x 5 - x 3, E₃ := x 6 - x 3, inj := T.inj,
    a := det3 (x 2 - x 3) (x 5 - x 3) (x 6 - x 3) / D,
    b := det3 (x 0 - x 3) (x 2 - x 3) (x 6 - x 3) / D,
    g := det3 (x 0 - x 3) (x 1 - x 3) (x 6 - x 3) / D,
    d := det3 (x 0 - x 3) (x 5 - x 3) (x 1 - x 3) / D,
    p := det3 (x 4 - x 3) (x 5 - x 3) (x 6 - x 3) / D,
    q := det3 (x 0 - x 3) (x 4 - x 3) (x 6 - x 3) / D,
    r := det3 (x 0 - x 3) (x 5 - x 3) (x 4 - x 3) / D,
    x0 := by simp only [nfP]; module
    x1 := by rw [← H.2.1]; exact c1
    x2 := by rw [← H.1]; exact c2
    x3 := by simp only [nfP]; module
    x4 := c4
    x5 := by simp only [nfP]; module
    x6 := by simp only [nfP]; module
    hD := T.det_ne
    ha := H.2.2.1, hb := H.2.2.2.1, hg := H.2.2.2.2.1, hd := H.2.2.2.2.2.1,
    hp := H.2.2.2.2.2.2.1, hq := H.2.2.2.2.2.2.2.1, hr := H.2.2.2.2.2.2.2.2.1,
    hab := H.2.2.2.2.2.2.2.2.2.1, hgd := H.2.2.2.2.2.2.2.2.2.2.1,
    t046_5 := H.2.2.2.2.2.2.2.2.2.2.2.1, t0246 := H.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t0146 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t024_1 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t146_2 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, t245_6 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    t145_0 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    tB125 := H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }

/-! ### Certificates in either orientation

The frame orientation `σ = sign D` is not fixed, so each certificate is stated with the sign
`σ = ±1` on every determinant test: for `σ = −1` the rims are read in the other order (edge
pairs) or at the view `−u` (single rims). -/

/-! ### Tools for the certificates -/

theorem nfV_ne_zero {E₁ E₂ E₃ : ℝ³} {α β γ : ℝ} (hD : det3 E₁ E₂ E₃ ≠ 0)
    (h : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) : nfV E₁ E₂ E₃ α β γ ≠ 0 := by
  intro h0
  apply hD
  refine det3_eq_zero_of_lin (α := α) (β := β) (γ := γ) h0 ?_
  rintro ⟨h1, h2, h3⟩
  rcases h with h | h | h <;> contradiction

/-! ### Certificates (§18.2): named views and rim certificates -/

/-- The direction of the line of two planes, through `p₀ p₁ p₂` and through `q₀ q₁ q₂`: the
cross product of the normals, `[A B D] C − [A B C] D` (`A = p₁ − p₀`, `B = p₂ − p₀`,
`C = q₁ − q₀`, `D = q₂ − q₀`). -/
noncomputable def planeLine (p₀ p₁ p₂ q₀ q₁ q₂ : ℝ³) : ℝ³ :=
  det3 (p₁ - p₀) (p₂ - p₀) (q₂ - q₀) • (q₁ - q₀) - det3 (p₁ - p₀) (p₂ - p₀) (q₁ - q₀) • (q₂ - q₀)

/-! ### The certificates of the cover, by family -/

/-- Rewrite the points of a normal form and the frame determinants: every test becomes
`σ * (det3c … * D)`. -/
macro "nf_simp " N:term:max : tactic =>
  `(tactic| simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    NF16.x0 $N, NF16.x1 $N, NF16.x2 $N, NF16.x3 $N, NF16.x4 $N, NF16.x5 $N,
    NF16.x6 $N, nfP_sub, det3_nfV])

/-- A vector identity of a normal form, checked coordinatewise. -/
macro "nf_vec " N:term:max : tactic =>
  `(tactic| (nf_simp $N; ext; simp only [nfP, nfV, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring))

/-- An orientation test of a normal form from the sign of its polynomial. -/
macro "nf_test " N:term:max hσD:term:max h:term : tactic =>
  `(tactic| (nf_simp $N; exact nf_pos $hσD $h (by simp only [det3c]; ring)))

end Minimality

end
