module

public import MinimalityExtra.BipyramidWithOutlinesAndAShortEdgeAtOneMetric
public import MinimalityExtra.BipyramidWithViewsOnAnApexFace

/-!
# A bipyramid over a pentagon: two outlines, the short edge and two rows at a view on two faces

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`, `o = C
    - D`.

The view `(R + n) p - R a o`, where `n = m - b s₁`, lies on the planes of two faces at `P`. The outline near it is `A E D P`, and in the limit `E` is at least
    as high as `A` and as `D`.
With `p·p` eliminated, these two rows are one linear inequality in the three numbers of the metric.

- `rowsAtTheFaceView`: the two rows.
- `rowNine`: the inequality.
- `contradiction`: the rows of the views and the heights, as inequalities between a few numbers.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace OutlinesAndShortEdge

open StoppedWall (Ring)
open SweepThroughAFace (view small ValuesAnyG)
open BipyramidOutlineRows (form row_lim faces)
open FlatOutlines (rowsAPCQ rowsAtTheClosedRim rowU)
open PolynomialAtAnApexEdge (rowsAtTheSecondView excess)
open ScalarTests (outlineAEDP)
open Minimality.TricappedViews (on off off')

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N p : ℝ}

/-- At the view `e + l p - (m / b) g` of the outline `A E D P` the vertex `E` is at least as high as `D` and as `A`. The face `D E P` may be edge-on. -/
theorem rowsAtTheEdge (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    {l : ℝ} (R0 : 0 < R) (l0 : 0 < l) (lI : 1 + (1 - c - k) / J * l < m / b) (lR : R * l + s1 ≤ m / b)
    (l4 : 0 < 1 + l - (1 - J - c) / k * (m / b)) :
    0 ≤ ⟪view x l 1 (-(m / b)), x 4 - x 3⟫ ∧ 0 ≤ ⟪view x l 1 (-(m / b)), x 4 - x 0⟫ := by
  obtain ⟨-, b0, m0, k0, -, -, -, -⟩ := W.pos
  have r0 : 0 < m / b := div_pos m0 b0
  have key : ∀ z0 z1 z2 : ℝ, (∀ j, 0 ≤ form ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![J, c, k]] j z0 z1 z2) →
      0 ≤ ⟪view x l 1 (-(m / b)), view x z0 z1 z2⟫ := by
    intro z0 z1 z2 hz
    have key := row_lim (r := ![5, 3, 4, 0]) (by decide) hL ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![J, c, k]] (fun j => ?_)
      (u0 := fun ε => l - 2 / R * ε) (u1 := fun _ => 1) (u2 := fun ε => -(m / b - ε)) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 0
      (by simp [form]; linarith) hz
    · simpa only [mul_zero, sub_zero] using key
    · fin_cases j
      · simp [view]
      · simp [view]
      · simp [view]
      · simp [view, W.hA]
    · have q3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < m / b - ε := small (by fun_prop) (by simpa using r0)
      have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < l - 2 / R * ε + 1 + (1 - J - c) / k * -(m / b - ε) := small (by fun_prop) (by simp; linarith)
      have q5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < l - 2 / R * ε := small (by fun_prop) (by simpa using l0)
      have q6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -((1 - c - k) / J * (l - 2 / R * ε) + 1 + -(m / b - ε)) := small (by fun_prop) (by simp; linarith)
      filter_upwards [q3, q4, q5, q6, self_mem_nhdsWithin] with ε p3 p4 p5 p6 (ε0 : 0 < ε)
      have e : R * (l - 2 / R * ε) = R * l - 2 * ε := by field_simp
      exact outlineAEDP W Vs (by linarith) (by linarith) (by linarith) p4 (by linarith) (by linarith)
  have r1 := key 0 1 0 (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have r2 := key (-J) (1 - c) (-k) (fun j => by fin_cases j <;> simp [form] <;> linarith)
  have e1 : view x 0 1 0 = x 4 - x 3 := by simp [view]
  have e2 : view x (-J) (1 - c) (-k) = x 4 - x 0 := by
    have h : x 4 - x 0 = (x 4 - x 3) - (x 0 - x 3) := by abel
    rw [h, W.hA]; unfold view; module
  rw [e1] at r1; rw [e2] at r2
  exact ⟨r1, r2⟩

/-- The same at `l = n / (R b)`, where the face `D E P` is edge-on. -/
theorem rowsAtTheFaceView (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (I0 : (1 - c - k) / J < 0) (R0 : 0 < R) (mb : m ≤ b) (ck : 1 < c + k) {ell : ℝ} (hl : ell * (c + k - 1) = (b - m) * J) (uR : R * ell + b * s1 < m)
    (u4 : 0 < k * (ell + b) - (1 - J - c) * m) :
    0 ≤ ⟪view x ((m - b * s1) / (R * b)) 1 (-(m / b)), x 4 - x 3⟫ ∧ 0 ≤ ⟪view x ((m - b * s1) / (R * b)) 1 (-(m / b)), x 4 - x 0⟫ := by
  obtain ⟨-, b0, -, k0, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have l0 : 0 ≤ ell := nonneg_of_mul_nonneg_left (hl ▸ mul_nonneg (sub_nonneg.2 mb) J0.le) (by linarith)
  have Il : (1 - c - k) / J * ell = -(b - m) := by
    rw [div_mul_eq_mul_div, div_eq_iff J0.ne']; linear_combination -hl
  obtain ⟨l, hl'⟩ : ∃ l, l = (m - b * s1) / (R * b) := ⟨_, rfl⟩
  rw [← hl']
  have ll : ell / b < l := by
    rw [hl', div_lt_div_iff₀ b0 (mul_pos R0 b0)]
    have := mul_lt_mul_of_pos_right (show R * ell < m - b * s1 by linarith) b0
    linarith
  have lR : R * l + s1 = m / b := by rw [hl']; field_simp; ring
  refine rowsAtTheEdge W hL Vs R0 ((div_nonneg l0 b0.le).trans_lt ll) ?_ lR.le ?_
  · have h := mul_lt_mul_of_neg_left ll I0
    have e : (1 - c - k) / J * (ell / b) = m / b - 1 := by
      rw [← mul_div_assoc, Il]; field_simp; ring
    linarith
  · have e : 1 + ell / b - (1 - J - c) / k * (m / b) = (k * (ell + b) - (1 - J - c) * m) / (k * b) := by
      field_simp; ring
    have := e ▸ div_pos u4 (mul_pos k0 b0)
    linarith

/-- The two rows with `p·p` eliminated. Here `g·g = 1`: `X = p·g`, `Z = o·g`, `M = p·e`, `oe = o·e`. -/
theorem rowNine {a b c J k m R n q l sig Z X op oo oe pp M : ℝ} (Z0 : 0 < Z) (bJ : 1 ≤ b * J + c)
    (hM : b * M = pp + m * X - a * op) (hoe : b * oe = op + m * Z - a * oo) (eX : X = (1 - l) * Z) (eop : op = (1 + q - sig) * Z) (eoo : oo = (1 - sig) * Z)
    (r1 : 0 ≤ (R + n) * M - R * a * oe)
    (r2 : 0 ≤ (1 - c) * ((R + n) * M - R * a * oe) - J * ((R + n) * pp - R * a * op) - k * ((R + n) * X - R * a * Z)) :
    J * a * (q * (R + n) + ((a - 1) * R - n) * sig) ≤ (k - J * m) * (R + n) * l + ((a - 1) * R - n) * (J * (a - m) + k) := by
  obtain ⟨E, hE⟩ : ∃ E, E = (R + n) * M - R * a * oe := ⟨_, rfl⟩
  rw [← hE] at r1 r2
  have eP : (R + n) * pp - R * a * op = b * E + ((R + n) * a * op + R * a * m * Z - R * a * a * oo - (R + n) * m * X) := by
    rw [hE]; linear_combination -(R + n) * hM + R * a * hoe
  rw [eP] at r2
  have h1 := mul_nonneg (sub_nonneg.2 bJ) r1
  have h2 : J * ((R + n) * a * op + R * a * m * Z - R * a * a * oo - (R + n) * m * X) + k * ((R + n) * X - R * a * Z) ≤ 0 := by linarith
  rw [eX, eop, eoo] at h2
  refine le_of_mul_le_mul_right ?_ Z0
  linear_combination h2

/-- The rows and the heights, with `g·g = 1`: `X = p·g`, `Z = o·g`, `S = e·g`, `M = p·e`, `Y = e·e`. -/
theorem contradiction {a b m s1 s0 R p ell ep lam kap de oo op pp X Z S M Y c J k oe : ℝ} (a1 : 1 < a) (b0 : 0 < b) (s10 : 0 < s1) (R0 : 0 < R) (oo0 : 0 < oo)
    (Ss : S ≤ s0) (ell0 : 0 ≤ ell) (kap0 : 0 < kap) (de0 : 0 < de)
    (XZ : X ≤ Z) (Z0 : 0 < Z) (S1 : s1 ≤ S) (MS : M ≤ S * X) (YM : Y ≤ M) (tP : b * s1 / R * pp ≤ b * M)
    (hY : b * b * Y = b * M + m * (b * S) - a * (op + m * Z - a * oo))
    (hS : b * S = X + m - a * Z) (hM : b * M = pp + m * X - a * op)
    (r1 : 0 ≤ op - oo) (r2 : 0 ≤ Z - oo) (r4 : 0 ≤ ep * oo - lam * (op - oo) - (kap - 1) * (Z - oo))
    (v1 : 0 ≤ a * (op - oo) + de * (X - Z))
    (v3 : 0 ≤ a * (1 - lam) * (op - oo) - a * kap * (Z - oo) + a * ep * oo + de * (1 - lam) * (X - Z) - de * kap * (1 - Z) + de * ep * Z)
    (Vw : Prop) (u : Vw → a * op ≤ (1 + ell) * pp)
    (row : b * s1 * m * (R - p * (b * S - b * s1) - X) ≤ (R - b * s1) * (b * s1 + (b * S - b * s1)) * ((1 + p * b) * X - (R + p * (b * s1))))
    (hoe : b * oe = op + m * Z - a * oo) (bJ1 : 1 ≤ b * J + c) (r9e : Vw → 0 ≤ (R + (m - b * s1)) * M - R * a * oe)
    (Vf : Prop) (r10 : Vf → op < pp ∧ (c * m + b * k) * (pp * Z - op * X) ≤ c * a * (pp * oo - op ^ 2))
    (r9a : Vw → 0 ≤ (1 - c) * ((R + (m - b * s1)) * M - R * a * oe) - J * ((R + (m - b * s1)) * pp - R * a * op) - k * ((R + (m - b * s1)) * X - R * a * Z))
    (key : ∀ q l sig v X W : ℝ, de * kap * W = (a + de) * ep + (1 - lam) * (a * q - de * l) - a * (ep + kap) * sig →
      0 ≤ q → 0 ≤ sig → sig < 1 → 0 ≤ l → de * l ≤ a * q → 0 ≤ v → v ≤ b * (s0 - s1) → v < m - b * s1 → X * (a - 1 + l) = (1 - l) * (m - b * s1 - v) →
      lam * q + (ep + kap - 1) * sig ≤ ep →
      a - 1 + l ≤ (m - b * s1 - v) * (1 + W) →
      (Vw → (1 + ell) * (1 - l) * (m - b * s1 - v) ≤ a * ell * (1 + q - sig)) →
      (1 ≤ b → (b * s1 + v) * (m * (a - 1 + l) - (b - 1) * (1 - l) * (m - b * s1 - v)) ≤ a * (q + (a - 1) * sig - (a - 1 - m)) * (m - b * s1 - v)) →
      (Vw → b * s1 * a * (1 + q - sig) ≤ (1 + ell) * R * (b * s1 + v) * (1 - l)) →
      b * s1 * m * (R - p * v - X) ≤ (R - b * s1) * (b * s1 + v) * ((1 + p * b) * X - (R + p * (b * s1))) →
      (Vw → J * a * (q * (R + (m - b * s1)) + ((a - 1) * R - (m - b * s1)) * sig) ≤
        (k - J * m) * (R + (m - b * s1)) * l + ((a - 1) * R - (m - b * s1)) * (J * (a - m) + k)) →
      (Vf → ∃ L, 0 < L ∧ (1 + L) * (1 + q - sig) ≤ a * (1 + q - sig) - (m - b * s1 - v) * (1 - l) ∧
        c * a * (q + sig * L) + (c * m + b * k) * l ≤ (c * a - (c * m + b * k)) * L) → False) : False := by
  have a0 : 0 < a := one_pos.trans a1
  have dk : 0 < de * kap := mul_pos de0 kap0
  obtain ⟨q, hq⟩ : ∃ q, q * Z = op - oo := ⟨_, div_mul_cancel₀ _ Z0.ne'⟩
  obtain ⟨l, hl⟩ : ∃ l, l * Z = Z - X := ⟨_, div_mul_cancel₀ _ Z0.ne'⟩
  obtain ⟨w, hw⟩ : ∃ w, (1 + w) * Z = 1 := ⟨1 / Z - 1, by rw [add_sub_cancel, one_div_mul_cancel Z0.ne']⟩
  obtain ⟨sig, hs⟩ : ∃ sig, sig * Z = Z - oo := ⟨_, div_mul_cancel₀ _ Z0.ne'⟩
  obtain ⟨W, hW⟩ : ∃ W, de * kap * W = (a + de) * ep + (1 - lam) * (a * q - de * l) - a * (ep + kap) * sig := ⟨_, mul_div_cancel₀ _ dk.ne'⟩
  have q0 : 0 ≤ q := nonneg_of_mul_nonneg_left (hq ▸ r1) Z0
  have l0 : 0 ≤ l := nonneg_of_mul_nonneg_left (hl ▸ sub_nonneg.2 XZ) Z0
  have sg0 : 0 ≤ sig := nonneg_of_mul_nonneg_left (hs ▸ r2) Z0
  have sg1 : sig < 1 := lt_of_mul_lt_mul_right (by rw [hs, one_mul]; linarith) Z0.le
  have eoo : oo = (1 - sig) * Z := by linear_combination hs
  have eop : op = (1 + q - sig) * Z := by linear_combination -hq + hs
  have s1' : lam * q + (ep + kap - 1) * sig ≤ ep := by
    refine le_of_mul_le_mul_right ?_ Z0
    have e : (lam * q + (ep + kap - 1) * sig) * Z = lam * (op - oo) + (ep + kap - 1) * (Z - oo) := by linear_combination lam * hq + (ep + kap - 1) * hs
    rw [e]; linarith
  have lq2 : de * l ≤ a * q := by
    refine le_of_mul_le_mul_right ?_ Z0
    rw [mul_assoc, mul_assoc, hq, hl]; linarith
  have wW : w ≤ W := by
    have h1 : de * kap * w * Z ≤ de * kap * W * Z := by
      have e1 : de * kap * w * Z = de * kap * (1 - Z) := by linear_combination de * kap * hw
      have e2 : de * kap * W * Z = (a + de) * ep * Z + (1 - lam) * (a * (op - oo) - de * (Z - X)) - a * (ep + kap) * (Z - oo) := by
        rw [hW, ← hq, ← hl, ← hs]; ring
      rw [e1, e2]; linarith
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_right h1 Z0) dk
  have eX : X = (1 - l) * Z := by linear_combination hl
  have eA : a * Z - X = (a - 1 + l) * Z := by linear_combination -hl
  have eS : m - b * S = a * Z - X := by linear_combination -hS
  have eV : m - b * s1 - (b * S - b * s1) = m - b * S := by ring
  have nv : 0 < m - b * S := by
    have := mul_lt_mul_of_pos_right a1 Z0
    linarith
  have ev : a - 1 + l = (m - b * S) * (1 + w) := by
    refine mul_right_cancel₀ Z0.ne' ?_
    rw [mul_assoc, hw, mul_one, eS, eA]
  have w1 : 0 < 1 + w := pos_of_mul_pos_left (hw.symm ▸ one_pos) Z0.le
  have hpp : pp ≤ a * op - (a * Z - X) * X := by
    have h1 := mul_le_mul_of_nonneg_left MS b0.le
    have h2 : b * (S * X) = (X + m - a * Z) * X := by rw [← hS]; ring
    linarith
  have k2' : Vw → (1 + ell) * (1 - l) * (m - b * S) ≤ a * ell * (1 + q - sig) := fun hv => by
    have u := u hv
    have h1 : (1 + ell) * ((a * Z - X) * X) ≤ a * ell * op := by
      have := mul_le_mul_of_nonneg_left hpp (by linarith : (0 : ℝ) ≤ 1 + ell)
      linarith
    have h3 : (1 + ell) * (a - 1 + l) * (1 - l) * Z * Z ≤ a * ell * (1 + q - sig) * Z := by
      rw [eA, eX, eop] at h1
      linarith
    have h5 : (1 + ell) * (a - 1 + l) * (1 - l) ≤ a * ell * (1 + q - sig) * (1 + w) := by
      refine le_of_mul_le_mul_right (le_of_mul_le_mul_right ?_ Z0) Z0
      have e : a * ell * (1 + q - sig) * (1 + w) * Z * Z = a * ell * (1 + q - sig) * Z := by linear_combination a * ell * (1 + q - sig) * Z * hw
      rw [e]; exact h3
    have k2 : (1 + ell) * (1 - l) * (m - b * S) ≤ a * ell * (1 + q - sig) := by
      refine le_of_mul_le_mul_right ?_ w1
      rw [ev] at h5
      linarith
    exact k2
  have k1 : a - 1 + l ≤ (m - b * S) * (1 + W) := ev ▸ mul_le_mul_of_nonneg_left (by linarith) nv.le
  have k3 : X * (a - 1 + l) = (1 - l) * (m - b * S) := by rw [eX, eS, eA]; ring
  have bS := mul_le_mul_of_nonneg_left S1 b0.le
  have bs := mul_le_mul_of_nonneg_left Ss b0.le
  have t0 : 0 < b * s1 := mul_pos b0 s10
  have bMX : b * M ≤ b * S * X := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left MS b0.le
  have enZ : (a - 1 + l) * Z = m - b * S := by rw [eS, eA]
  have k4 : 1 ≤ b → b * S * (m * (a - 1 + l) - (b - 1) * (1 - l) * (m - b * S)) ≤ a * (q + (a - 1) * sig - (a - 1 - m)) * (m - b * S) := by
    intro b1
    have h6 : 0 ≤ (b - 1) * (b * S * X) - m * (b * S) + a * ((q + (a - 1) * sig - (a - 1 - m)) * Z) := by
      have h7 := mul_le_mul_of_nonneg_left YM (mul_nonneg b0.le b0.le)
      have h8 := mul_le_mul_of_nonneg_left bMX (sub_nonneg.2 b1)
      have e : op + m * Z - a * oo = (q + (a - 1) * sig - (a - 1 - m)) * Z := by rw [eop, eoo]; ring
      rw [hY, e] at h7
      linarith
    have h9 := mul_nonneg h6 (add_nonneg (sub_pos.2 a1).le l0)
    rw [← enZ, eX] at *
    linarith
  have k5 : Vw → b * s1 * a * (1 + q - sig) ≤ (1 + ell) * R * (b * S) * (1 - l) := fun hv => by
    have u := u hv
    refine le_of_mul_le_mul_right ?_ Z0
    have h6 : b * s1 * pp ≤ R * (b * M) := by
      have h := mul_le_mul_of_nonneg_left tP R0.le
      have e : R * (b * s1 / R * pp) = b * s1 * pp := by field_simp
      linarith
    have h7 := mul_le_mul_of_nonneg_left u t0.le
    have h8 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ 1 + ell)
    have h9 := mul_le_mul_of_nonneg_left bMX (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + ell) R0.le)
    have e1 : b * s1 * a * (1 + q - sig) * Z = b * s1 * (a * op) := by rw [eop]; ring
    have e2 : (1 + ell) * R * (b * S) * (1 - l) * Z = (1 + ell) * R * (b * S * X) := by rw [eX]; ring
    rw [e1, e2]; linarith
  have ev' : b * s1 + (b * S - b * s1) = b * S := by ring
  refine key q l sig (b * S - b * s1) X W hW q0 sg0 sg1 l0 lq2 (by linarith) (by linarith) (by rw [← sub_pos, eV]; exact nv) (by rw [eV]; exact k3) s1'
    (by rw [eV]; exact k1) (fun hv => by rw [eV]; exact k2' hv) (by rw [eV, ev']; exact k4) (fun hv => by rw [ev']; exact k5 hv) row
    (fun hv => rowNine Z0 bJ1 hM hoe eX eop eoo (r9e hv) (r9a hv)) (fun hf => ?_)
  obtain ⟨opp, r10⟩ := r10 hf
  have op0 : 0 < op := by linarith
  have hLL : (pp / op - 1) * op = pp - op := by rw [sub_mul, div_mul_cancel₀ _ op0.ne', one_mul]
  obtain ⟨L, hL'⟩ : ∃ L, L = pp / op - 1 := ⟨_, rfl⟩
  rw [← hL'] at hLL
  refine ⟨L, pos_of_mul_pos_left (hLL ▸ sub_pos.2 opp) op0.le, ?_, ?_⟩
  · rw [eV]
    refine le_of_mul_le_mul_right ?_ Z0
    have e1 : (1 + L) * (1 + q - sig) * Z = pp := by
      rw [mul_assoc, ← eop]; linarith
    have e2 : (a * (1 + q - sig) - (m - b * S) * (1 - l)) * Z = a * op - (a * Z - X) * X := by
      rw [eop, eS, eX]; ring
    rw [e1, e2]; exact hpp
  · refine le_of_mul_le_mul_right ?_ (mul_pos Z0 op0)
    linear_combination r10 - (c * a * Z - (c * m + b * k) * Z - c * a * (Z - oo)) * hLL + c * a * op * hq + c * a * (L * op) * hs
      + (c * m + b * k) * op * hl

/-- The statement for one solid. The rows of the first view are there only under the premise `Vw`, that this view has its signs, and the row of the
view in the plane of a face at an apex only if that view has its signs. -/
theorem rupert {ell I ep lam kap de p : ℝ} (W : Ring x U V a b m i d f J c k) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k)
    (hR : (1 - i) * R = f - d * s1) (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1) (hl : ell * (c + k - 1) = (b - m) * J) (hI : I * J = 1 - c - k)
    (hep : ep * b = c * (a - 1 - m) - b * (J + k - 1)) (hlam : lam * b = J * b + c) (hkap : kap * b = k * b + m * c) (hde : de = b - m - I) (er : p * (b * (1 -
        i)) = d)
    (s10 : 0 < s1) (K : 0 < b * (1 - i) - d * (a - 1)) (ck : 1 < c + k) (mb : m ≤ b) (Vw : Prop) (uR : Vw → R * ell + b * s1 < m) (n0 : b * s1 < m) (kap0 : 0 < kap)
    (z4m : k * (1 - b) + (1 - J - c) * m < 0) (z4z : k * (1 - b) + (1 - J - c) * (b - I) < 0) (w0 : b * s0 ≤ H + m) (ep1 : 0 < ep) (sR : b * s1 ≤ R) (km : J *
        m < k) (Jc : 1 ≤ J + c) (bJ : 1 ≤ b * J + c)
    (fd : (1 - i) * (1 - c - k) < J * (f - d))
    (key : ∀ q l sig v X W : ℝ, de * kap * W = (a + de) * ep + (1 - lam) * (a * q - de * l) - a * (ep + kap) * sig →
      0 ≤ q → 0 ≤ sig → sig < 1 → 0 ≤ l → de * l ≤ a * q → 0 ≤ v → v ≤ b * (s0 - s1) → v < m - b * s1 → X * (a - 1 + l) = (1 - l) * (m - b * s1 - v) →
      lam * q + (ep + kap - 1) * sig ≤ ep →
      a - 1 + l ≤ (m - b * s1 - v) * (1 + W) →
      (Vw → (1 + ell) * (1 - l) * (m - b * s1 - v) ≤ a * ell * (1 + q - sig)) →
      (1 ≤ b → (b * s1 + v) * (m * (a - 1 + l) - (b - 1) * (1 - l) * (m - b * s1 - v)) ≤ a * (q + (a - 1) * sig - (a - 1 - m)) * (m - b * s1 - v)) →
      (Vw → b * s1 * a * (1 + q - sig) ≤ (1 + ell) * R * (b * s1 + v) * (1 - l)) →
      b * s1 * m * (R - p * v - X) ≤ (R - b * s1) * (b * s1 + v) * ((1 + p * b) * X - (R + p * (b * s1))) →
      (Vw → J * a * (q * (R + (m - b * s1)) + ((a - 1) * R - (m - b * s1)) * sig) ≤
        (k - J * m) * (R + (m - b * s1)) * l + ((a - 1) * R - (m - b * s1)) * (J * (a - m) + k)) →
      (R * ell + b * s1 < m ∧ b * s0 < m ∧ H * ell + b * s0 ≤ m →
        ∃ L, 0 < L ∧ (1 + L) * (1 + q - sig) ≤ a * (1 + q - sig) - (m - b * s1 - v) * (1 - l) ∧
          c * a * (q + sig * L) + (c * m + b * k) * l ≤ (c * a - (c * m + b * k)) * L) → False) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  have ep0 : 0 ≤ ep := ep1.le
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
  have de0 : 0 < de := by linarith
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * hR - es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 i1).ne')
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
  have C : SweepThroughAFace.Core x U V a b m i d f J c k s1 R := ShortHeights.core W es hR (by linarith) (by
    have := mul_pos ep1 b0
    linarith)
  obtain ⟨-, an, -⟩ := C.values
  have a1 : 1 < a := by linarith
  have v : 1 - f - i * (a - m) < (i * b - d) * s1 := by
    have e : (i * b - d) * s1 - (1 - f - i * (a - m)) = (1 - i) * (R - 1) + i * (a - 1 - (m - b * s1)) := by linear_combination -hR
    have h := add_pos (mul_pos (sub_pos.2 i1) (sub_pos.2 R1)) (mul_pos i0 (sub_pos.2 an))
    linarith
  have p0 : 0 < p := pos_of_mul_pos_left (er.symm ▸ C.d0) (mul_pos b0 (sub_pos.2 i1)).le
  -- the three views
  have rU := fun (hv : Vw) => (rowU W hL Vs ck mb hl (uR hv) u4).2
  have rO := rowsAtTheClosedRim W hL Vs R1 ck n0 mb z4m (by linarith) front
  have rV := rowsAtTheSecondView W hL Vs R1 I0 n0 (z := b - I) (by linarith) (by rw [eI]; linarith) (F _ z4z)
    (add_pos a0 (mul_pos G0 (by linarith))) w0 front
  have R0 : 0 < R := one_pos.trans R1
  have r9 := fun (hv : Vw) => rowsAtTheFaceView W hL Vs I0 R0 mb ck hl (uR hv) u4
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
  have V9 : (R + (m - b * s1)) • p - (R * a) • o = (R * b) • view x ((m - b * s1) / (R * b)) 1 (-(m / b)) := by
    rw [mul_smul R a, ao, hp, he, hg]; unfold view; match_scalars <;> field_simp <;> ring
  have w9e : Vw → 0 ≤ ⟪(R + (m - b * s1)) • p - (R * a) • o, e⟫ := fun hv => by
    rw [V9, real_inner_smul_left, he]; exact mul_nonneg (mul_pos R0 b0).le (r9 hv).1
  have w9a : Vw → 0 ≤ ⟪(R + (m - b * s1)) • p - (R * a) • o, e - (J • p + c • e + k • g)⟫ := fun hv => by
    have h : x 4 - x 0 = e - (J • p + c • e + k • g) := by rw [hp, he, hg, ← W.hA]; abel
    rw [V9, real_inner_smul_left, ← h]; exact mul_nonneg (mul_pos R0 b0).le (r9 hv).2
  simp only [inner_add_right, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left] at w9e w9a
  obtain ⟨o1, o2, -, o4⟩ := rO
  obtain ⟨v1, v3⟩ := rV
  rw [V1] at o1 o2 o4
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
  obtain ⟨-, -, XZ, Z0, S1, Ss, MS⟩ := ApexEdgeHeights.heights (H := H) (s0 := s0) (s1 := s1) W ⟨hA, hH, es, s10, n0, v, K⟩ hL (X := X) (Z := Z) (S := S) (by
      rw [← hp, ← hg]; exact hX.symm) (by rw [← ho, ← hg]; exact hZ.symm)
    (by rw [← he, ← hg]; exact hS.symm)
  rw [← he, ← hp, ← hg, ← hX, ← c4] at MS
  have q : ∀ v : ℝ, ∃ z : ℝ, v = z * ⟪x 6 - x 3, x 6 - x 3⟫ := fun v => ⟨_, (div_mul_cancel₀ v (hg ▸ gg.ne')).symm⟩
  obtain ⟨M, hM⟩ := q ⟪x 5 - x 3, x 4 - x 3⟫
  obtain ⟨Y, hY⟩ := q ⟪x 4 - x 3, x 4 - x 3⟫
  obtain ⟨P, hP⟩ := q ⟪x 5 - x 3, x 5 - x 3⟫
  have hX' : ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ := by rw [← hp, ← hg]; exact hX.symm
  have hS' : ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫ := by rw [← he, ← hg]; exact hS.symm
  obtain ⟨-, -, -, -, -, -, YM, MS', tP, -⟩ := ShortHeights.lengths C s10 n0 sR km Jc bJ fd hA hH hL hX' hS' hM hY hP
  obtain ⟨r2, r3, -⟩ := ShortHeights.shortEdgeRows C er s10 n0 sR km Jc bJ fd hL hX' hS' hM hY hP
  have row := shortRow b0 s10 (one_pos.trans R1) p0 sR YM MS' r2 r3
  have oo0 : 0 < ⟪o, o⟫ := by
    refine real_inner_self_pos.2 fun h => ?_
    rw [h, inner_zero_left] at hZ
    exact (mul_pos Z0 gg).ne' hZ
  have ae : ⟪a • o, e⟫ = ⟪p - b • e + m • g, e⟫ := by rw [ao]
  have aoo : ⟪a • o, o⟫ = ⟪p - b • e + m • g, o⟫ := by rw [ao]
  have n : ∀ t : ℝ, t = t / ⟪g, g⟫ * ⟪g, g⟫ := fun t => (div_mul_cancel₀ _ gg.ne').symm
  have h9o : b * (⟪o, e⟫ / ⟪g, g⟫) = ⟪o, p⟫ / ⟪g, g⟫ + m * Z - a * (⟪o, o⟫ / ⟪g, g⟫) := by
    refine mul_right_cancel₀ gg.ne' ?_
    have e1 : b * (⟪o, e⟫ / ⟪g, g⟫) * ⟪g, g⟫ = b * ⟪o, e⟫ := by rw [mul_assoc, ← n]
    have e2 : (⟪o, p⟫ / ⟪g, g⟫ + m * Z - a * (⟪o, o⟫ / ⟪g, g⟫)) * ⟪g, g⟫ = ⟪o, p⟫ + m * ⟪o, g⟫ - a * ⟪o, o⟫ := by
      rw [sub_mul, add_mul, mul_assoc m, hZ, mul_assoc a, ← n, ← n]
    rw [e1, e2]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at aoo
    linear_combination aoo + b * real_inner_comm e o - real_inner_comm p o - m * real_inner_comm g o
  have eM9 : ⟪p, e⟫ = M * ⟪g, g⟫ := by rw [hp, he, hg]; exact hM
  have h9e : Vw → 0 ≤ (R + (m - b * s1)) * M - R * a * (⟪o, e⟫ / ⟪g, g⟫) := fun hv => by
    refine le_of_mul_le_mul_right ?_ gg
    have e1 : ((R + (m - b * s1)) * M - R * a * (⟪o, e⟫ / ⟪g, g⟫)) * ⟪g, g⟫ = (R + (m - b * s1)) * ⟪p, e⟫ - R * a * ⟪o, e⟫ := by
      rw [eM9]; field_simp
    rw [zero_mul, e1]; exact w9e hv
  have h9a : Vw → 0 ≤ (1 - c) * ((R + (m - b * s1)) * M - R * a * (⟪o, e⟫ / ⟪g, g⟫))
      - J * ((R + (m - b * s1)) * (⟪p, p⟫ / ⟪g, g⟫) - R * a * (⟪o, p⟫ / ⟪g, g⟫)) - k * ((R + (m - b * s1)) * X - R * a * Z) := fun hv => by
    refine le_of_mul_le_mul_right ?_ gg
    have e1 : ((1 - c) * ((R + (m - b * s1)) * M - R * a * (⟪o, e⟫ / ⟪g, g⟫))
          - J * ((R + (m - b * s1)) * (⟪p, p⟫ / ⟪g, g⟫) - R * a * (⟪o, p⟫ / ⟪g, g⟫)) - k * ((R + (m - b * s1)) * X - R * a * Z)) * ⟪g, g⟫
        = (1 - c) * ((R + (m - b * s1)) * ⟪p, e⟫ - R * a * ⟪o, e⟫) - J * ((R + (m - b * s1)) * ⟪p, p⟫ - R * a * ⟪o, p⟫)
          - k * ((R + (m - b * s1)) * ⟪p, g⟫ - R * a * ⟪o, g⟫) := by
      rw [eM9, ← hX, ← hZ]; field_simp
    rw [zero_mul, e1]
    linear_combination w9a hv
  have h10 : R * ell + b * s1 < m ∧ b * s0 < m ∧ H * ell + b * s0 ≤ m →
      ⟪o, p⟫ / ⟪g, g⟫ < ⟪p, p⟫ / ⟪g, g⟫ ∧ (c * m + b * k) * (⟪p, p⟫ / ⟪g, g⟫ * Z - ⟪o, p⟫ / ⟪g, g⟫ * X) ≤
        c * a * (⟪p, p⟫ / ⟪g, g⟫ * (⟪o, o⟫ / ⟪g, g⟫) - (⟪o, p⟫ / ⟪g, g⟫) ^ 2) := by
    rintro ⟨f1, f2, f3⟩
    obtain ⟨h, -, -, -, -, -, opp, -⟩ := ViewsOnAnApexFace.row W (ell := ell)
      ⟨es, hR, hA, hH, hl, s10, K, ck, mb, f1, z4m, w0, sub_nonneg.1 front, f2, f3⟩ hL rfl rfl rfl rfl rfl
    rw [← ho, ← hp, ← hg, ← hX, ← hZ] at h
    rw [← ho, ← hp] at opp
    refine ⟨div_lt_div_of_pos_right opp gg, ?_⟩
    refine le_of_mul_le_mul_right ?_ (mul_pos gg gg)
    have e1 : (c * m + b * k) * (⟪p, p⟫ / ⟪g, g⟫ * Z - ⟪o, p⟫ / ⟪g, g⟫ * X) * (⟪g, g⟫ * ⟪g, g⟫)
        = (c * m + b * k) * (⟪p, p⟫ * (Z * ⟪g, g⟫) - ⟪o, p⟫ * (X * ⟪g, g⟫)) := by field_simp
    have e2 : c * a * (⟪p, p⟫ / ⟪g, g⟫ * (⟪o, o⟫ / ⟪g, g⟫) - (⟪o, p⟫ / ⟪g, g⟫) ^ 2) * (⟪g, g⟫ * ⟪g, g⟫)
        = c * a * (⟪p, p⟫ * ⟪o, o⟫ - ⟪o, p⟫ ^ 2) := by field_simp
    rw [e1, e2]; exact h
  refine contradiction (Vw := Vw) (oo := ⟪o, o⟫ / ⟪g, g⟫) (op := ⟪o, p⟫ / ⟪g, g⟫) (pp := ⟪p, p⟫ / ⟪g, g⟫) (M := M) (Y := Y) (X := X) (Z := Z) (S := S)
    a1 b0 s10 (one_pos.trans R1) (div_pos oo0 gg) Ss ell0 kap0 de0 XZ Z0 S1 MS' YM ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ row
    (c := c) (J := J) (k := k) (oe := ⟪o, e⟫ / ⟪g, g⟫) h9o bJ h9e _ h10 h9a key
  · have e : ⟪p, p⟫ / ⟪g, g⟫ = P := by
      rw [show ⟪p, p⟫ = P * ⟪g, g⟫ by rw [hp, hg]; exact hP, mul_div_cancel_right₀ _ gg.ne']
    rw [e]; exact tP
  · have eY : ⟪e, e⟫ = Y * ⟪g, g⟫ := by rw [he, hg]; exact hY
    have eM : ⟪p, e⟫ = M * ⟪g, g⟫ := by rw [hp, he, hg]; exact hM
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at ae aoo
    have c6 := real_inner_comm e o
    have c7 := real_inner_comm e g
    have c8 := real_inner_comm g o
    have c9 := real_inner_comm p o
    refine mul_right_cancel₀ gg.ne' ?_
    have e1 : (b * M + m * (b * S) - a * (⟪o, p⟫ / ⟪g, g⟫ + m * Z - a * (⟪o, o⟫ / ⟪g, g⟫))) * ⟪g, g⟫
        = b * (M * ⟪g, g⟫) + m * (b * (S * ⟪g, g⟫)) - a * (⟪o, p⟫ + m * (Z * ⟪g, g⟫) - a * ⟪o, o⟫) := by
      field_simp
    rw [e1, hS, hZ, ← eM, show b * b * Y * ⟪g, g⟫ = b * b * ⟪e, e⟫ by rw [eY]; ring]
    linear_combination b * ae - a * aoo + b * m * c7 - a * b * c6 + a * m * c8 + a * c9
  · refine mul_right_cancel₀ gg.ne' ?_
    linear_combination b * hS - hX + a * hZ + ag + a * c2
  · refine mul_right_cancel₀ gg.ne' ?_
    have eM : ⟪p, e⟫ = M * ⟪g, g⟫ := by rw [hp, he, hg]; exact hM
    have e2 : (⟪p, p⟫ / ⟪g, g⟫ + m * X - a * (⟪o, p⟫ / ⟪g, g⟫)) * ⟪g, g⟫ = ⟪p, p⟫ + m * ⟪p, g⟫ - a * ⟪o, p⟫ := by
      rw [sub_mul, add_mul, mul_assoc m, hX, mul_assoc a, ← n, ← n]
    rw [e2, mul_assoc, ← eM]
    simp only [← c4, ← c3] at ap
    linear_combination ap + a * c1
  all_goals try intro hv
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
    rw [e1, e2]; linear_combination rU hv

end OutlinesAndShortEdge

open OutlinesAndShortEdge in
theorem bipyramidWithNoMetricForTwoOutlinesTheShortEdgeAndTwoRowsAtAFaceViewIsLocallyRupert :
    BipyramidWithNoMetricForTwoOutlinesTheShortEdgeAndTwoRowsAtAFaceViewIsLocallyRupert := by
  intro x U V a b m i d f J c k s1 R H s0 ell I ep lam kap de p u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hm hA hB c0 d0 iJ J1 es hR hH1 hH2 hl hI hep hlam hkap hde er
    s10 K ck mb uR z4m z4z w0 ep0 sR km Jc bJ fd key A
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨u0, u1, u2, u3, u4, v0, v1, v2, v3, v4, hm, hA, hB, c0, d0, iJ, J1⟩
  obtain ⟨-, b0, m0, R1, ell0, -⟩ := signs (W.map A) es hR K hl er ck mb uR hep ep0
  have n0 : b * s1 < m := by
    have := mul_nonneg (one_pos.trans R1).le ell0
    linarith
  have kap0 : 0 < kap := pos_of_mul_pos_left (hkap ▸ add_pos (mul_pos W.pos.2.2.2.1 b0) (mul_pos m0 c0)) b0.le
  exact rupert (W.map A) es hR hH1 hH2 hl hI hep hlam hkap hde er s10 K ck mb True (fun _ => uR) n0 kap0 z4m z4z w0.le ep0 sR km Jc bJ fd
    fun q l sig v X W' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 _ =>
      key q l sig v X W' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (h13 trivial) h14 (h15 trivial) h16 (h17 trivial)

open OutlinesAndShortEdge in
theorem bipyramidWithANegativeQuadraticBeyondALowerBoundAtAShortEdgeIsLocallyRupert :
    BipyramidWithANegativeQuadraticBeyondALowerBoundAtAShortEdgeIsLocallyRupert := by
  intro x U V a b m i d f J c k s1 R H s0 ell I ep lam kap de p u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hm hA hB c0 d0 iJ J1 es hR hH1 hH2 hl hI hep hlam hkap hde er
    s10 K ck mb uR z4m z4z w0 ep0 sR km Jc bJ fd test A
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨u0, u1, u2, u3, u4, v0, v1, v2, v3, v4, hm, hA, hB, c0, d0, iJ, J1⟩
  obtain ⟨a1, b0, m0, R1, ell0, p0⟩ := signs (W.map A) es hR K hl er ck mb uR hep ep0
  have R0 : 0 < R := one_pos.trans R1
  have t0 : 0 < b * s1 := mul_pos b0 s10
  have n0 : b * s1 < m := by
    have := mul_nonneg (one_pos.trans R1).le ell0
    linarith
  have kap0 : 0 < kap := pos_of_mul_pos_left (hkap ▸ add_pos (mul_pos W.pos.2.2.2.1 b0) (mul_pos m0 c0)) b0.le
  refine rupert (W.map A) es hR hH1 hH2 hl hI hep hlam hkap hde er s10 K ck mb True (fun _ => uR) n0 kap0 z4m z4z w0.le ep0 sR km Jc bJ fd ?_
  intro q l sig v X W' _ q0 _ sg1 l0 _ v0 vz vn hx _ _ h3 _ h5 row _ _
  have low := slope (one_pos.trans a1) t0 ell0 R0 q0 sg1 v0 (h3 trivial) (h5 trivial)
  exact no_point b0 m0 t0 sR p0 v0 (sub_pos.2 a1) (below (sub_pos.2 a1) l0 vn hx) row (test v v0 vz vn low)

end MinimalityExtra
