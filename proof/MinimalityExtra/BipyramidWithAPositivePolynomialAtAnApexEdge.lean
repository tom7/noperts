module

public import MinimalityExtra.BipyramidWithTwoOrThreeQuadrilateralOutlines
public import MinimalityExtra.ApexEdgeHeights

/-!
# A bipyramid over a pentagon: the heights along an apex edge and one polynomial

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`, `o = C - D`,
and `a o = p - b e + m g`.

- `rowsAtTheSecondView`: the four rows of the outline `A P C Q` in the view `a o + (b - m - I) g`.
- `excess`: `b (1 - k) < c m`.
- `contradiction`: the rows and the heights along the edge `D Q`, in coordinates.
- `concave_between`: a concave quadratic is positive between two points where it is positive.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace PolynomialAtAnApexEdge

open StoppedWall (Ring)
open SweepThroughAFace (view small ValuesAnyG)
open BipyramidOutlineRows (faces back)
open ScalarTests (outlineQCPA)
open FlatOutlines (rowsAPCQ rowsAtTheRim rowU)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N : ℝ}

/-- The four rows in the view `p - b e + z g`, past the rim. -/
theorem rowsAtTheSecondView (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (R1 : 1 < R) (I0 : (1 - c - k) / J < 0) (n0 : b * s1 < m) {z : ℝ} (mz : m < z) (zb : (1 - c - k) / J + z ≤ b) (z4 : 1 - b + (1 - J - c) / k * z < 0)
    (z1 : 0 < a + G * (z - m)) (w0 : b * s0 ≤ H + m) (front : 0 ≤ c * (a - 1 - m) - b * (J + k - 1)) :
    0 ≤ ⟪view x 1 (-b) z, view x (a - 1) b (-m)⟫ ∧ 0 ≤ ⟪view x 1 (-b) z, view x (1 - J) (-c) (-k)⟫ := by
  obtain ⟨a0, b0, m0, -, -, -, -, -⟩ := W.pos
  have bb : b ≠ 0 := b0.ne'
  have eu : (m * G + 1 - a) / b * -b = -(m * G + 1 - a) := by rw [mul_neg, div_mul_cancel₀ _ bb]
  have ev : (N + m - a) / b * -b = -(N + m - a) := by rw [mul_neg, div_mul_cancel₀ _ bb]
  have er : -(m / b) * -b = m := by rw [neg_mul_neg, div_mul_cancel₀ _ bb]
  have eb : -b / b = -1 := by rw [neg_div, div_self bb]
  have key := rowsAPCQ W hL front (u0 := fun ε => 1 + ε) (u2 := fun _ => z) (by fun_prop) (by fun_prop) ?_ ?_
  · exact ⟨by simpa using key.1, by simpa using key.2.2.1⟩
  · have q0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < R * (1 + ε) + s1 * -b + z := small (by fun_prop) (by simp; linarith)
    have q1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 + ε + (m * G + 1 - a) / b * -b + G * z := small (by fun_prop) (by
      rw [add_zero, eu]; linarith)
    have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + ε + -b + (1 - J - c) / k * z) := small (by fun_prop) (by simp; linarith)
    have q5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * (1 + ε) + s0 * -b + z := small (by fun_prop) (by simp; linarith)
    have q6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < N * (1 + ε) + (N + m - a) / b * -b + z := small (by fun_prop) (by
      rw [add_zero, ev]; linarith)
    filter_upwards [q0, q1, q4, q5, q6, self_mem_nhdsWithin] with ε p0 p1 p4 p5 p6 (ε0 : 0 < ε)
    have Iε := mul_neg_of_neg_of_pos I0 ε0
    exact outlineQCPA W Vs p0 p1 (by rw [er]; linarith) (neg_pos.1 p4) p5 p6 (by rw [eb]; linarith) (by linarith)
  · have : 0 < b * (z - m + a) := mul_pos b0 (by linarith)
    refine this.trans_eq ?_
    simp

/-- The number `c m - b (1 - k)` is positive. -/
theorem excess {b m J c k s1 R ell : ℝ} (b0 : 0 < b) (c0 : 0 < c) (J0 : 0 < J) (ck : 1 < c + k) (R1 : 1 < R)
    (hl : ell * (c + k - 1) = (b - m) * J) (eR : (1 - J) * R - k = c * s1) (uR : R * ell + b * s1 < m) : b * (1 - k) < c * m := by
  by_contra h
  have h1 : b * J ≤ c * ell := by
    have : b * J * (c + k - 1) ≤ c * ell * (c + k - 1) := by
      have h2 : b * (c + k - 1) ≤ c * (b - m) := by linarith
      have := mul_le_mul_of_nonneg_right h2 J0.le
      have e : c * ell * (c + k - 1) = c * (b - m) * J := by linear_combination c * hl
      linarith
    exact le_of_mul_le_mul_right this (by linarith)
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ R)
  have h4 := mul_lt_mul_of_pos_left uR c0
  have h5 : c * (b * s1) = b * ((1 - J) * R - k) := by rw [eR]; ring
  have h6 := mul_lt_mul_of_pos_left R1 b0
  linarith

/-- The rows and the heights, with `g·g = 1`: `X = p·g`, `Z = o·g`, `S = e·g`, `M = p·e`. -/
theorem contradiction {a b m s1 ell ep lam kap de oo op pp X Z S M : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ell0 : 0 ≤ ell) (ep0 : 0 ≤ ep) (kap1 : 1 ≤ kap) (de0 : 0 < de)
    (n0 : b * s1 < m) (XZ : X ≤ Z) (Z0 : 0 < Z) (S1 : s1 ≤ S) (MS : M ≤ S * X)
    (hS : b * S = X + m - a * Z) (hM : b * M = pp + m * X - a * op)
    (r1 : 0 ≤ op - oo) (r2 : 0 ≤ Z - oo) (r4 : 0 ≤ ep * oo - lam * (op - oo) - (kap - 1) * (Z - oo))
    (v1 : 0 ≤ a * (op - oo) + de * (X - Z))
    (v3 : 0 ≤ a * (1 - lam) * (op - oo) - a * kap * (Z - oo) + a * ep * oo + de * (1 - lam) * (X - Z) - de * kap * (1 - Z) + de * ep * Z)
    (u : a * op ≤ (1 + ell) * pp)
    (key : ∀ q l W : ℝ, de * kap * W = (a + de) * ep + (1 - lam) * (a * q - de * l) → 0 ≤ q → lam * q ≤ ep → 0 ≤ l → de * l ≤ a * q →
      a - 1 + l ≤ (m - b * s1) * (1 + W) → a * ell * (1 + q) * (1 + W) < (1 + ell) * (a - 1 + l) * (1 - l)) : False := by
  have kap0 : 0 < kap := by linarith
  have dk : 0 < de * kap := mul_pos de0 kap0
  obtain ⟨q, hq⟩ : ∃ q, q * Z = op - oo := ⟨_, div_mul_cancel₀ _ Z0.ne'⟩
  obtain ⟨l, hl⟩ : ∃ l, l * Z = Z - X := ⟨_, div_mul_cancel₀ _ Z0.ne'⟩
  obtain ⟨w, hw⟩ : ∃ w, (1 + w) * Z = 1 := ⟨1 / Z - 1, by rw [add_sub_cancel, one_div_mul_cancel Z0.ne']⟩
  obtain ⟨W, hW⟩ : ∃ W, de * kap * W = (a + de) * ep + (1 - lam) * (a * q - de * l) := ⟨_, mul_div_cancel₀ _ dk.ne'⟩
  have q0 : 0 ≤ q := nonneg_of_mul_nonneg_left (hq ▸ r1) Z0
  have l0 : 0 ≤ l := nonneg_of_mul_nonneg_left (hl ▸ sub_nonneg.2 XZ) Z0
  have lq : lam * q ≤ ep := by
    refine le_of_mul_le_mul_right ?_ Z0
    have h1 := mul_nonneg (sub_nonneg.2 kap1) r2
    have h2 := mul_le_mul_of_nonneg_left (sub_nonneg.1 r2) ep0
    rw [mul_assoc, hq]; linarith
  have lq2 : de * l ≤ a * q := by
    refine le_of_mul_le_mul_right ?_ Z0
    rw [mul_assoc, mul_assoc, hq, hl]; linarith
  have wW : w ≤ W := by
    have h1 : de * kap * w * Z ≤ de * kap * W * Z := by
      have e1 : de * kap * w * Z = de * kap * (1 - Z) := by linear_combination de * kap * hw
      have e2 : de * kap * W * Z = (a + de) * ep * Z + (1 - lam) * (a * (op - oo) - de * (Z - X)) := by
        rw [hW, ← hq, ← hl]; ring
      have h2 := mul_le_mul_of_nonneg_left (sub_nonneg.1 r2) (mul_nonneg a0.le (add_nonneg ep0 kap0.le))
      rw [e1, e2]; linarith
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_right h1 Z0) dk
  have n1 : 0 ≤ m - b * s1 := by linarith
  have bS := mul_le_mul_of_nonneg_left S1 b0.le
  have eX : X = (1 - l) * Z := by linear_combination hl
  have eA : a * Z - X = (a - 1 + l) * Z := by linear_combination -hl
  have low : a - 1 + l ≤ (m - b * s1) * (1 + W) := by
    have h1 : a - 1 + l ≤ (m - b * s1) * (1 + w) := by
      refine le_of_mul_le_mul_right ?_ Z0
      rw [mul_assoc, hw, ← eA]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) n1)
  have k1 := key q l W hW q0 lq l0 lq2 low
  have hpp : pp ≤ a * op - (a * Z - X) * X := by
    have h1 := mul_le_mul_of_nonneg_left MS b0.le
    have h2 : b * (S * X) = (X + m - a * Z) * X := by rw [← hS]; ring
    linarith
  have h1 : (1 + ell) * ((a * Z - X) * X) ≤ a * ell * op := by
    have := mul_le_mul_of_nonneg_left hpp (by linarith : (0 : ℝ) ≤ 1 + ell)
    linarith
  have h2 : op ≤ (1 + q) * Z := by
    have := sub_nonneg.1 r2
    linarith
  have h3 : (1 + ell) * (a - 1 + l) * (1 - l) * Z * Z ≤ a * ell * (1 + q) * Z := by
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg a0.le ell0))
    rw [eA, eX] at h4
    linarith
  have h5 : (1 + ell) * (a - 1 + l) * (1 - l) ≤ a * ell * (1 + q) * (1 + w) := by
    refine le_of_mul_le_mul_right (le_of_mul_le_mul_right ?_ Z0) Z0
    have e : a * ell * (1 + q) * (1 + w) * Z * Z = a * ell * (1 + q) * Z := by linear_combination a * ell * (1 + q) * Z * hw
    rw [e]; exact h3
  have h6 : a * ell * (1 + q) * (1 + w) ≤ a * ell * (1 + q) * (1 + W) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg a0.le ell0) (by linarith))
  linarith

/-- A concave quadratic is positive between `0` and `y` if it is positive at both. -/
theorem concave_between {A B C t y : ℝ} (A0 : 0 ≤ A) (t0 : 0 ≤ t) (ty : t ≤ y) (h0 : 0 < C) (h1 : 0 < -A * y ^ 2 + B * y + C) : 0 < -A * t ^ 2 + B * t + C := by
  rcases t0.eq_or_lt with rfl | tp
  · simpa using h0
  have y0 : 0 < y := tp.trans_le ty
  refine pos_of_mul_pos_right (a := y) ?_ y0.le
  have h2 := mul_nonneg (sub_nonneg.2 ty) h0.le
  have h3 := mul_pos tp h1
  have h4 := mul_nonneg (mul_nonneg (mul_nonneg A0 tp.le) y0.le) (sub_nonneg.2 ty)
  linear_combination h2 + h3 + h4

/-- The polynomial condition from the two inequalities. -/
theorem of_two {a ell ep lam kap de e0 w0 w1 q l W : ℝ} (a0 : 0 < a) (ell0 : 0 ≤ ell) (ep0 : 0 ≤ ep) (lam0 : 0 < lam) (lam1 : lam ≤ 1) (kap0 : 0 < kap) (de0 : 0 < de)
    (he : lam * e0 = ep) (h0 : de * kap * w0 = (a + de) * ep) (h1 : de * kap * w1 = (1 - lam) * a)
    (PA : a * ell * (1 + e0) * (1 + w0 + w1 * e0) < (1 + ell) * (a - 1))
    (PB : a * ell * (1 + e0) * (1 + w0) < (1 + ell) * (a - 1 + a * e0 / de) * (1 - a * e0 / de))
    (hW : de * kap * W = (a + de) * ep + (1 - lam) * (a * q - de * l)) (q0 : 0 ≤ q) (lq : lam * q ≤ ep) (l0 : 0 ≤ l) (lq2 : de * l ≤ a * q) :
    a * ell * (1 + q) * (1 + W) < (1 + ell) * (a - 1 + l) * (1 - l) := by
  have dk : 0 < de * kap := mul_pos de0 kap0
  have qe : q ≤ e0 := le_of_mul_le_mul_left (he ▸ lq) lam0
  have e00 : 0 ≤ e0 := q0.trans qe
  have w00 : 0 ≤ w0 := nonneg_of_mul_nonneg_right (h0 ▸ mul_nonneg (by linarith) ep0) dk
  have w10 : 0 ≤ w1 := nonneg_of_mul_nonneg_right (h1 ▸ mul_nonneg (by linarith) a0.le) dk
  obtain ⟨τ, hτ⟩ : ∃ τ, kap * τ = 1 - lam := ⟨_, mul_div_cancel₀ _ kap0.ne'⟩
  have τ0 : 0 ≤ τ := nonneg_of_mul_nonneg_right (hτ ▸ sub_nonneg.2 lam1) kap0
  have eW : W = w0 + w1 * q - τ * l := by
    refine mul_left_cancel₀ dk.ne' ?_
    linear_combination hW - h0 - q * h1 + de * l * hτ
  have M0 : 0 < 1 + ell := by linarith
  have C0 : 0 ≤ a * ell := mul_nonneg a0.le ell0
  obtain ⟨s, hs⟩ : ∃ s, s = a / de := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hs ▸ (div_pos a0 de0).le
  have es : ∀ t, a * t / de = s * t := fun t => by rw [hs]; ring
  have ew : τ * s = w1 := by
    refine mul_left_cancel₀ dk.ne' ?_
    have e : de * s = a := by rw [hs]; exact mul_div_cancel₀ _ de0.ne'
    linear_combination kap * τ * e + a * hτ - h1
  have mono : ∀ t, 0 ≤ t → t ≤ e0 → a * ell * (1 + t) * (1 + w0 + w1 * t) < (1 + ell) * (a - 1) := fun t t0 te => by
    refine lt_of_le_of_lt ?_ PA
    have h2 := mul_le_mul_of_nonneg_left te w10
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) C0) (by linarith) (by have := mul_nonneg w10 t0; linarith) (mul_nonneg C0 (by linarith))
  have F0 := mono q q0 qe
  have G0 : a * ell * (1 + w0) < (1 + ell) * (a - 1) := by
    have := mono 0 le_rfl e00
    simpa using this
  have Fz : 0 < (1 + ell) * (a - 1 + s * q) * (1 - s * q) - a * ell * (1 + q) * (1 + w0) := by
    rw [es] at PB
    have := concave_between (A := (1 + ell) * s ^ 2) (B := (1 + ell) * (2 - a) * s - a * ell * (1 + w0))
      (C := (1 + ell) * (a - 1) - a * ell * (1 + w0)) (mul_nonneg M0.le (sq_nonneg s)) q0 qe (by linarith) (by linear_combination PB)
    linear_combination this
  have lz : l ≤ s * q := by
    have e : s * q = a * q / de := (es q).symm
    rw [e, le_div_iff₀' de0]; exact lq2
  have Fl := concave_between (A := 1 + ell) (B := (1 + ell) * (2 - a) + a * ell * (1 + q) * τ)
    (C := (1 + ell) * (a - 1) - a * ell * (1 + q) * (1 + w0 + w1 * q)) M0.le l0 lz (by linarith)
    (by
      have e : -(1 + ell) * (s * q) ^ 2 + ((1 + ell) * (2 - a) + a * ell * (1 + q) * τ) * (s * q) +
          ((1 + ell) * (a - 1) - a * ell * (1 + q) * (1 + w0 + w1 * q))
          = (1 + ell) * (a - 1 + s * q) * (1 - s * q) - a * ell * (1 + q) * (1 + w0) := by
        linear_combination a * ell * (1 + q) * q * ew
      rw [e]; exact Fz)
  rw [eW]; linear_combination Fl

/-- The statement for one solid. -/
theorem rupert {ell I ep lam kap de : ℝ} (W : Ring x U V a b m i d f J c k) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k)
    (hR : (1 - i) * R = f - d * s1) (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1) (hl : ell * (c + k - 1) = (b - m) * J) (hI : I * J = 1 - c - k)
    (hep : ep * b = c * (a - 1 - m) - b * (J + k - 1)) (hlam : lam * b = J * b + c) (hkap : kap * b = k * b + m * c) (hde : de = b - m - I)
    (s10 : 0 < s1) (v : 1 - f - i * (a - m) < (i * b - d) * s1) (K : 0 < b * (1 - i) - d * (a - 1)) (ck : 1 < c + k) (mb : m ≤ b) (uR : R * ell + b * s1 < m)
    (z4m : k * (1 - b) + (1 - J - c) * m < 0) (z4z : k * (1 - b) + (1 - J - c) * (b - I) < 0) (w0 : b * s0 < H + m) (ep0 : 0 ≤ ep)
    (key : ∀ q l W : ℝ, de * kap * W = (a + de) * ep + (1 - lam) * (a * q - de * l) → 0 ≤ q → lam * q ≤ ep → 0 ≤ l → de * l ≤ a * q →
      a - 1 + l ≤ (m - b * s1) * (1 + W) → a * ell * (1 + q) * (1 + W) < (1 + ell) * (a - 1 + l) * (1 - l)) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have i1 : i < 1 := W.iJ.trans W.J1
  obtain ⟨G, hG⟩ : ∃ G, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  obtain ⟨N, hN⟩ : ∃ N, N * (i * b - d) = b * (1 - f) + d * (m - a) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 di).ne'⟩
  obtain ⟨R1, Vs, -⟩ := faces W es hR hH hA hG hN
  have eI : (1 - c - k) / J = I := by rw [← hI, mul_div_cancel_right₀ _ J0.ne']
  have I0 : (1 - c - k) / J < 0 := div_neg_of_neg_of_pos (by linarith) J0
  have II : I < 0 := eI ▸ I0
  have ell0 : 0 ≤ ell := nonneg_of_mul_nonneg_left (hl ▸ mul_nonneg (sub_nonneg.2 mb) J0.le) (by linarith)
  have n0 : b * s1 < m := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ R) ell0
    linarith
  have de0 : 0 < de := by linarith
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * hR - es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 i1).ne')
  have kap1 : 1 ≤ kap := by
    have h := excess b0 c0 J0 ck R1 hl eR uR
    refine le_of_mul_le_mul_right ?_ b0
    linarith
  have G0 : 0 < G := pos_of_mul_pos_left (hG.symm ▸ K) L0.le
  have F : ∀ z, k * (1 - b) + (1 - J - c) * z < 0 → 1 - b + (1 - J - c) / k * z < 0 := fun z h => by
    have e : 1 - b + (1 - J - c) / k * z = (k * (1 - b) + (1 - J - c) * z) / k := by field_simp
    rw [e]; exact div_neg_of_neg_of_pos h k0
  have u4 : 0 < k * (ell + b) - (1 - J - c) * m := by
    have h1 : 1 - J - c < k := by linarith [W.iJ, W.J1]
    have h2 := mul_lt_mul_of_pos_right h1 m0
    have h3 := mul_le_mul_of_nonneg_left (show m ≤ ell + b by linarith) k0.le
    linarith
  have front : 0 ≤ c * (a - 1 - m) - b * (J + k - 1) := hep ▸ mul_nonneg ep0 b0.le
  -- the three views
  have rU := (rowU W hL Vs ck mb hl uR u4).2
  have rO := rowsAtTheRim W hL Vs R1 ck n0 mb (B := 0) le_rfl z4m (by simpa using z4m.le) (by linarith) (by linarith) (by linarith) front
  have rV := rowsAtTheSecondView W hL Vs R1 I0 n0 (z := b - I) (by linarith) (by rw [eI]; linarith) (F _ z4z)
    (add_pos a0 (mul_pos G0 (by linarith))) w0.le front
  -- the vectors
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = x 6 - x 3 := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = x 2 - x 3 := ⟨_, rfl⟩
  have ao : a • o = p - b • e + m • g := by
    rw [hp, W.hm, ho, he, hg]; module
  have gg : 0 < ⟪g, g⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [← hg, h]; simp [det3]
  have ap : ⟪a • o, p⟫ = ⟪p - b • e + m • g, p⟫ := by rw [ao]
  have ag : ⟪a • o, g⟫ = ⟪p - b • e + m • g, g⟫ := by rw [ao]
  have V1 : view x 1 (-b) m = a • o := by
    rw [ao, hp, he, hg]; unfold view; module
  have VP : view x (a - 1) b (-m) = a • (p - o) := by
    have : a • (p - o) = a • p - a • o := smul_sub _ _ _
    rw [this, ao, hp, he, hg]; unfold view; module
  have VQ : view x (-1) b (a - m) = a • (g - o) := by
    have : a • (g - o) = a • g - a • o := smul_sub _ _ _
    rw [this, ao, hp, he, hg]; unfold view; module
  have eA : view x J c k = (1 - ep) • o + lam • (p - o) + kap • (g - o) := by
    have h : b • view x J c k = b • ((1 - ep) • o + lam • (p - o) + kap • (g - o)) := by
      have e1 : b • ((1 - ep) • o + lam • (p - o) + kap • (g - o))
          = (lam * b) • p + (kap * b) • g + ((b - ep * b - lam * b - kap * b) / a) • (a • o) := by
        match_scalars <;> field_simp
        ring
      have e2 : (b - ep * b - lam * b - kap * b) / a = -c := by
        rw [div_eq_iff a0.ne', hep, hlam, hkap]; ring
      rw [e1, e2, ao, hlam, hkap, hp, he, hg]; unfold view; module
    exact smul_right_injective ℝ³ b0.ne' h
  have PA : view x (1 - J) (-c) (-k) = ep • o + (1 - lam) • (p - o) - kap • (g - o) := by
    have h : view x (1 - J) (-c) (-k) = p - view x J c k := by rw [hp]; unfold view; module
    rw [h, eA]; module
  have QA : view x (-J) (-c) (1 - k) = ep • o - lam • (p - o) - (kap - 1) • (g - o) := by
    have h : view x (-J) (-c) (1 - k) = g - view x J c k := by rw [hg]; unfold view; module
    rw [h, eA]; module
  have V2 : view x 1 (-b) (b - I) = a • o + de • g := by
    rw [ao, hde, hp, he, hg]; unfold view; module
  have VU : view x ell b (-m) = (1 + ell) • p - a • o := by
    rw [ao, hp, he, hg]; unfold view; module
  obtain ⟨o1, o2, -, o4⟩ := rO
  obtain ⟨v1, v3⟩ := rV
  rw [add_zero, V1] at o1 o2 o4
  rw [VP] at o1
  rw [VQ] at o2
  rw [QA] at o4
  rw [V2, VP] at v1
  rw [V2, PA] at v3
  rw [VU, ← hp] at rU
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at o1 o2 o4 v1 v3 rU ap ag
  have o1' : 0 ≤ ⟪o, p⟫ - ⟪o, o⟫ := nonneg_of_mul_nonneg_right (b := ⟪o, p⟫ - ⟪o, o⟫) (a := a * a) (by linear_combination o1) (mul_pos a0 a0)
  have o2' : 0 ≤ ⟪o, g⟫ - ⟪o, o⟫ := nonneg_of_mul_nonneg_right (b := ⟪o, g⟫ - ⟪o, o⟫) (a := a * a) (by linear_combination o2) (mul_pos a0 a0)
  have o4' : 0 ≤ ep * ⟪o, o⟫ - lam * (⟪o, p⟫ - ⟪o, o⟫) - (kap - 1) * (⟪o, g⟫ - ⟪o, o⟫) :=
    nonneg_of_mul_nonneg_right (a := a) (by linear_combination o4) a0
  have c1 := real_inner_comm p o
  have c2 := real_inner_comm g o
  have c3 := real_inner_comm g p
  have c4 := real_inner_comm e p
  have c5 := real_inner_comm g e
  simp only [← c2] at v1 v3
  rw [c1] at ap
  rw [c2] at ag
  have v1' : 0 ≤ a * (⟪o, p⟫ - ⟪o, o⟫) + de * (⟪p, g⟫ - ⟪o, g⟫) := by
    have h : 0 ≤ a * (a * (⟪o, p⟫ - ⟪o, o⟫) + de * (⟪p, g⟫ - ⟪o, g⟫)) := by
      simp only [← c3] at v1
      linear_combination v1
    exact nonneg_of_mul_nonneg_right h a0
  -- the heights
  obtain ⟨X, hX⟩ : ∃ X, X * ⟪g, g⟫ = ⟪p, g⟫ := ⟨_, div_mul_cancel₀ _ gg.ne'⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z * ⟪g, g⟫ = ⟪o, g⟫ := ⟨_, div_mul_cancel₀ _ gg.ne'⟩
  obtain ⟨S, hS⟩ : ∃ S, S * ⟪g, g⟫ = ⟪e, g⟫ := ⟨_, div_mul_cancel₀ _ gg.ne'⟩
  obtain ⟨-, -, XZ, Z0, S1, -, MS⟩ := ApexEdgeHeights.heights (H := H) (s0 := s0) (s1 := s1) W ⟨hA, hH, es, s10, n0, v, K⟩ hL (X := X) (Z := Z) (S := S) (by rw [← hp, ← hg]; exact hX.symm) (by rw [← ho, ← hg]; exact hZ.symm)
    (by rw [← he, ← hg]; exact hS.symm)
  rw [← he, ← hp, ← hg, ← hX, ← c4] at MS
  have n : ∀ t : ℝ, t = t / ⟪g, g⟫ * ⟪g, g⟫ := fun t => (div_mul_cancel₀ _ gg.ne').symm
  refine contradiction (oo := ⟪o, o⟫ / ⟪g, g⟫) (op := ⟪o, p⟫ / ⟪g, g⟫) (pp := ⟪p, p⟫ / ⟪g, g⟫) (M := ⟪p, e⟫ / ⟪g, g⟫) (X := X) (Z := Z) (S := S)
    a0 b0 ell0 ep0 kap1 de0 n0 XZ Z0 S1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ key
  · refine le_of_mul_le_mul_right ?_ gg
    rw [← n]; linear_combination MS
  · refine mul_right_cancel₀ gg.ne' ?_
    linear_combination b * hS - hX + a * hZ + ag + a * c2
  · refine mul_right_cancel₀ gg.ne' ?_
    have e1 : b * (⟪p, e⟫ / ⟪g, g⟫) * ⟪g, g⟫ = b * ⟪p, e⟫ := by rw [mul_assoc, ← n]
    have e2 : (⟪p, p⟫ / ⟪g, g⟫ + m * X - a * (⟪o, p⟫ / ⟪g, g⟫)) * ⟪g, g⟫ = ⟪p, p⟫ + m * ⟪p, g⟫ - a * ⟪o, p⟫ := by
      rw [sub_mul, add_mul, mul_assoc m, hX, mul_assoc a, ← n, ← n]
    rw [e1, e2]
    simp only [← c4, ← c3] at ap
    linear_combination ap + a * c1
  all_goals refine le_of_mul_le_mul_right ?_ gg
  · rw [zero_mul, sub_mul, ← n, ← n]; exact o1'
  · rw [zero_mul, sub_mul, ← n, hZ]; exact o2'
  · have e1 : (ep * (⟪o, o⟫ / ⟪g, g⟫) - lam * (⟪o, p⟫ / ⟪g, g⟫ - ⟪o, o⟫ / ⟪g, g⟫) - (kap - 1) * (Z - ⟪o, o⟫ / ⟪g, g⟫)) * ⟪g, g⟫
        = ep * ⟪o, o⟫ - lam * (⟪o, p⟫ - ⟪o, o⟫) - (kap - 1) * (⟪o, g⟫ - ⟪o, o⟫) := by
      rw [← hZ]; field_simp
    rw [zero_mul, e1]; exact o4'
  · have e1 : (a * (⟪o, p⟫ / ⟪g, g⟫ - ⟪o, o⟫ / ⟪g, g⟫) + de * (X - Z)) * ⟪g, g⟫ = a * (⟪o, p⟫ - ⟪o, o⟫) + de * (⟪p, g⟫ - ⟪o, g⟫) := by
      rw [← hX, ← hZ]; field_simp
    rw [zero_mul, e1]; exact v1'
  · have e1 : (a * (1 - lam) * (⟪o, p⟫ / ⟪g, g⟫ - ⟪o, o⟫ / ⟪g, g⟫) - a * kap * (Z - ⟪o, o⟫ / ⟪g, g⟫) + a * ep * (⟪o, o⟫ / ⟪g, g⟫)
          + de * (1 - lam) * (X - Z) - de * kap * (1 - Z) + de * ep * Z) * ⟪g, g⟫
        = a * (1 - lam) * (⟪o, p⟫ - ⟪o, o⟫) - a * kap * (⟪o, g⟫ - ⟪o, o⟫) + a * ep * ⟪o, o⟫
          + de * (1 - lam) * (⟪p, g⟫ - ⟪o, g⟫) - de * kap * (⟪g, g⟫ - ⟪o, g⟫) + de * ep * ⟪o, g⟫ := by
      rw [← hX, ← hZ]; field_simp
    rw [zero_mul, e1]
    simp only [← c3] at v3
    linear_combination v3
  · have e1 : a * (⟪o, p⟫ / ⟪g, g⟫) * ⟪g, g⟫ = a * ⟪o, p⟫ := by rw [mul_assoc, ← n]
    have e2 : (1 + ell) * (⟪p, p⟫ / ⟪g, g⟫) * ⟪g, g⟫ = (1 + ell) * ⟪p, p⟫ := by rw [mul_assoc, ← n]
    rw [e1, e2]; linear_combination rU

end PolynomialAtAnApexEdge

open PolynomialAtAnApexEdge in
theorem bipyramidWithAPositivePolynomialAtAnApexEdgeIsLocallyRupert : BipyramidWithAPositivePolynomialAtAnApexEdgeIsLocallyRupert := by
  intro x U V a b m i d f J c k s1 R H s0 ell I ep lam kap de u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hm hA hB c0 d0 iJ J1 es hR hH1 hH2 hl hI hep hlam hkap hde
    s10 v K ck mb uR z4m z4z w0 ep0 key A
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨u0, u1, u2, u3, u4, v0, v1, v2, v3, v4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact rupert (W.map A) es hR hH1 hH2 hl hI hep hlam hkap hde s10 v K ck mb uR z4m z4z w0 ep0 key

open PolynomialAtAnApexEdge in
theorem bipyramidWithTwoQuadraticInequalitiesAtAnApexEdgeIsLocallyRupert : BipyramidWithTwoQuadraticInequalitiesAtAnApexEdgeIsLocallyRupert := by
  intro x U V a b m i d f J c k s1 R H s0 ell I ep lam kap de e0 w0' w1 u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hm hA hB c0 d0 iJ J1 es hR hH1 hH2 hl hI hep hlam hkap hde
    s10 v K ck mb uR z4m z4z w0 ep0 lam1 he h0 h1 PA PB
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨u0, u1, u2, u3, u4, v0, v1, v2, v3, v4, hm, hA, hB, c0, d0, iJ, J1⟩
  obtain ⟨a0, b0, m0, k0, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans iJ
  have II : I < 0 := neg_of_mul_neg_left (b := J) (by linarith) J0.le
  have ell0 : 0 ≤ ell := nonneg_of_mul_nonneg_left (hl ▸ mul_nonneg (sub_nonneg.2 mb) J0.le) (by linarith)
  have de0 : 0 < de := by linarith
  have lam0 : 0 < lam := pos_of_mul_pos_left (b := b) (by have := mul_pos J0 b0; linarith) b0.le
  have kap0 : 0 < kap := pos_of_mul_pos_left (b := b) (by have := mul_pos k0 b0; have := mul_pos m0 c0; linarith) b0.le
  exact bipyramidWithAPositivePolynomialAtAnApexEdgeIsLocallyRupert x U V a b m i d f J c k s1 R H s0 ell I ep lam kap de u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hm hA hB
    c0 d0 iJ J1 es hR hH1 hH2 hl hI hep hlam hkap hde s10 v K ck mb uR z4m z4z w0 ep0 fun q l W' hW q0 lq l0 lq2 _ =>
      of_two a0 ell0 ep0 lam0 lam1 kap0 de0 he h0 h1 PA PB hW q0 lq l0 lq2

end MinimalityExtra
