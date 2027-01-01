module

public import MinimalityExtra
public import MinimalityExtra.BipyramidWithTwoOrThreeQuadrilateralOutlines
public import MinimalityExtra.ApexEdgeHeights
public import MinimalityExtra.LeverPentagon
public import MinimalityExtra.PentagonalBipyramid.Statements4

/-!
# A bipyramid over a pentagon: views in the plane of a face at an apex

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`, `o = C - D`,
and `a o = p - b e + m g`.

The views `a o - (1 + w) p` are in the plane of the face `P C D`. At one of them `P` is as high as `D`. This view is not beyond the place where the face `A E Q` turns
(outline `A E D P`), and next to it the outline is `A P D E Q`. There `A` is not higher than `D`, which is one inequality between the products of `o`, `p`, `g`.

- `outlineQAPDE`: the outline from the signs of the faces.
- `pentagon`: if `P` is higher than `D`, then `A` is not higher than `P`.
- `atZero`: the same at the view `w = 0`, from the outline `A P D Q`.
- `row`: the inequality. `row_letters`: the same in the numbers `q`, `l`, `sigma`, `L`.
- `solid`: a condition on the shape alone.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace ViewsOnAnApexFace

open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view small view_pos view_neg ne_zero_of_pos ValuesAnyG)
open BipyramidOutlineRows (form row_lim back faces)
open ScalarTests (outlineAPDQ outlineQCPA)
open FlatOutlines (rowsAPCQ rowU)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R G N : ℝ}

/-- The outline `6 0 5 3 4`. -/
theorem outlineQAPDE (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) {vp ve vg : ℝ}
    (u0 : 0 < R * vp + s1 * ve + vg) (u2 : 0 < -(m / b) * ve - vg) (u3 : -vg < 0) (u4 : vp + ve + (1 - J - c) / k * vg < 0)
    (v0 : 0 < H * vp + s0 * ve + vg) (v3 : 0 < -vp) (v4 : (1 - c - k) / J * vp + ve + vg < 0) :
    HasOutline x (view x vp ve vg) ![6, 0, 5, 3, 4] := by
  have P0 := view_pos Vs.u0 u0
  refine outline_of W (ne_zero_of_pos P0) _ ![5, 0, 2, 8, 8] ![9, 4, 3, 3, 9] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)
  · fin_cases j
    exacts [view_pos Vs.v0 v0, P0, view_pos Vs.u2 u2, view_pos Vs.v3 v3, view_pos Vs.v3 v3]
  · fin_cases j
    exacts [view_neg Vs.v4 v4, view_neg Vs.u4 u4, view_neg Vs.u3 u3, view_neg Vs.u3 u3, view_neg Vs.v4 v4]

/-- The plane of `D`, `P`, `Q`, with `E` behind it. -/
theorem front (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) :
    ∃ (n : ℝ³) (t : ℝ), 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = -(t * ve) := by
  obtain ⟨-, b0, m0, -, -, -, -, -⟩ := W.pos
  obtain ⟨t2, h2, H2⟩ := Vs.u2
  obtain ⟨t3, h3, H3⟩ := Vs.u3
  refine ⟨t3 • U 2 - t2 • U 3, t2 * t3 * (m / b), mul_pos (mul_pos h2 h3) (div_pos m0 b0), fun vp ve vg => ?_⟩
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, H2, H3]; ring

/-- In a view next to the plane of the face `P C D`, with the outline `A P D E Q`: if `P` is higher than `D`, then `A` is not higher than `P`. -/
theorem pentagon (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (F1 : (1 - J - c) / k < 1) (mb : m ≤ b) {w : ℝ} (w0 : 0 < w) (hR : R * w + b * s1 < m) (hH : H * w + b * s0 < m)
    (hI : -((1 - c - k) / J) * w < b - m) (P0 : 0 < ⟪view x (-w) (-b) m, x 5 - x 3⟫) :
    ⟪view x (-w) (-b) m, x 0 - x 5⟫ ≤ 0 := by
  obtain ⟨-, b0, m0, -, -, -, -, -⟩ := W.pos
  by_contra! A0
  have er : -(m / b) * -b = m := by rw [neg_mul_neg, div_mul_cancel₀ _ b0.ne']
  have Fm : (1 - J - c) / k * m < m := by
    have := mul_lt_mul_of_pos_right F1 m0
    linarith
  have cv : ∀ z : ℝ³, Continuous fun ε : ℝ => ⟪view x (-w) (-b) (m - ε), z⟫ := fun z => by unfold view; fun_prop
  have q0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < R * -w + s1 * -b + (m - ε) := small (by fun_prop) (by simp; linarith)
  have q3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < m - ε := small (by fun_prop) (by simpa using m0)
  have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(-w + -b + (1 - J - c) / k * (m - ε)) := small (by fun_prop) (by simp; linarith)
  have q5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < H * -w + s0 * -b + (m - ε) := small (by fun_prop) (by simp; linarith)
  have q9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -((1 - c - k) / J * -w + -b + (m - ε)) := small (by fun_prop) (by simp; linarith)
  have qP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪view x (-w) (-b) (m - ε), x 5 - x 3⟫ := small (cv _) (by simpa using P0)
  have qA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪view x (-w) (-b) (m - ε), x 0 - x 5⟫ := small (cv _) (by simpa using A0)
  obtain ⟨ε, ⟨p0, p3, p4, p5, p9, pP, pA⟩, ε0⟩ :=
    ((q0.and (q3.and (q4.and (q5.and (q9.and (qP.and qA)))))).and self_mem_nhdsWithin).exists
  replace ε0 : 0 < ε := ε0
  have ho := outlineQAPDE W Vs p0 (by rw [er]; linarith) (by linarith) (neg_pos.1 p4) p5 (by linarith) (neg_pos.1 p9)
  obtain ⟨n, t, t0, hn⟩ := front W Vs
  have e5 : x 5 - x 6 = view x 1 0 (-1) := by unfold view; module
  have e3 : x 3 - x 6 = view x 0 0 (-1) := by unfold view; module
  have e0 : x 0 - x 6 = view x J c (k - 1) := by
    have e : x 0 - x 6 = (x 0 - x 3) - (x 6 - x 3) := by abel
    rw [e, W.hA]; unfold view; module
  have e4 : x 4 - x 6 = view x 0 1 (-1) := by unfold view; module
  refine hL (pentagonWithTriangleInFrontLocally 7 x _ ![6, 0, 5, 3, 4] (by decide) ho n ?_ ?_ ?_ ?_ ?_ (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))))
  · rw [hn]; linarith [mul_pos t0 b0]
  · show ⟪n, x 5 - x 6⟫ = 0
    rw [e5, hn]; simp
  · show ⟪n, x 3 - x 6⟫ = 0
    rw [e3, hn]; simp
  · show ⟪n, x 0 - x 6⟫ < 0
    rw [e0, hn]; linarith [mul_pos t0 W.c0]
  · show ⟪n, x 4 - x 6⟫ < 0
    rw [e4, hn]; linarith
  · show ⟪x 3, _⟫ < ⟪x 5, _⟫
    rw [real_inner_comm, inner_sub_left] at pP; linarith
  · show ⟪x 5, _⟫ < ⟪x 0, _⟫
    rw [real_inner_comm, inner_sub_left] at pA; linarith

/-- The view `w = 0`, a limit of views with the outline `A P D Q`: `A` is not higher than `P`. -/
theorem atZero (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (F1 : (1 - J - c) / k < 1) (I0 : (1 - c - k) / J < 0) (mb : m ≤ b) (hs : b * s0 < m) :
    ⟪view x 0 (-b) m, x 0 - x 5⟫ ≤ 0 := by
  obtain ⟨-, b0, m0, -, -, -, -, -⟩ := W.pos
  have c0 := W.c0
  have er : -(m / b) * b = -m := by rw [neg_mul, div_mul_cancel₀ _ b0.ne']
  have Fm : (1 - J - c) / k * m < m := by
    have := mul_lt_mul_of_pos_right F1 m0
    linarith
  have ss : b * s1 < b * s0 := mul_lt_mul_of_pos_left Vs.ss b0
  have key := row_lim (r := ![0, 5, 3, 6]) (by decide) hL ![![J, c, k], ![1, 0, 0], ![0, 0, 0], ![0, 0, 1]] (fun j => ?_)
    (u0 := fun ε => -ε) (u1 := fun _ => b) (u2 := fun ε => -(m - ε ^ 2)) (by fun_prop) (by fun_prop) (by fun_prop) ?_ 1
    (by simp [form, b0]) (z0 := J - 1) (z1 := c) (z2 := k) (fun j => ?_)
  · have e1 : view x (-0) b (-(m - 0 ^ 2)) = -view x 0 (-b) m := by unfold view; module
    have e2 : view x (J - 1) c k = x 0 - x 5 := by
      have e : x 0 - x 5 = (x 0 - x 3) - (x 5 - x 3) := by abel
      rw [e, W.hA]; unfold view; module
    have key' : 0 ≤ ⟪view x (-0) b (-(m - 0 ^ 2)), view x (J - 1) c k⟫ := key
    rw [e1, e2, inner_neg_left] at key'; linarith
  · fin_cases j <;> simp [view, W.hA]
  · have q0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(R * -ε + s1 * b + -(m - ε ^ 2)) := small (by fun_prop) (by simp; linarith)
    have q3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < - -(m - ε ^ 2) := small (by fun_prop) (by simpa using m0)
    have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -ε + b + (1 - J - c) / k * -(m - ε ^ 2) := small (by fun_prop) (by simp; linarith)
    have q5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(H * -ε + s0 * b + -(m - ε ^ 2)) := small (by fun_prop) (by simp; linarith)
    have q7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - ε := small (by fun_prop) (by simp)
    filter_upwards [q0, q3, q4, q5, q7, self_mem_nhdsWithin] with ε p0 p3 p4 p5 p7 (ε0 : 0 < ε)
    have ε2 : 0 < ε ^ 2 := pow_pos ε0 2
    have Iε := mul_pos_of_neg_of_neg I0 (neg_neg_of_pos ε0)
    exact outlineAPDQ W Vs (by linarith) (by rw [er]; linarith) p3 p4 (by linarith) (by rw [div_self b0.ne']; linarith) (by linarith) (by linarith)
  · fin_cases j <;> simp [form] <;> linarith

/-- The view `a o` at the rim, also with `b s₀ = H + m`: `P` and `Q` are at least as high as `C`. -/
theorem rim (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (R1 : 1 < R) (I0 : (1 - c - k) / J < 0) (n0 : b * s1 < m) (mb : m ≤ b) (w4 : k * (1 - b) + (1 - J - c) * m < 0) (w0 : b * s0 ≤ H + m)
    (front : b * (J + k - 1) ≤ c * (a - 1 - m)) :
    0 ≤ ⟪view x 1 (-b) m, view x (a - 1) b (-m)⟫ ∧ 0 ≤ ⟪view x 1 (-b) m, view x (-1) b (a - m)⟫ := by
  obtain ⟨a0, b0, m0, k0, -, -, -, -⟩ := W.pos
  have bb : b ≠ 0 := b0.ne'
  have eu : (m * G + 1 - a) / b * -b = -(m * G + 1 - a) := by rw [mul_neg, div_mul_cancel₀ _ bb]
  have ev : (N + m - a) / b * -b = -(N + m - a) := by rw [mul_neg, div_mul_cancel₀ _ bb]
  have er : -(m / b) * -b = m := by rw [neg_mul_neg, div_mul_cancel₀ _ bb]
  have eb : -b / b = -1 := by rw [neg_div, div_self bb]
  have F4 : 1 - b + (1 - J - c) / k * m < 0 := by
    have e : 1 - b + (1 - J - c) / k * m = (k * (1 - b) + (1 - J - c) * m) / k := by field_simp
    rw [e]; exact div_neg_of_neg_of_pos w4 k0
  obtain ⟨K, hK⟩ : ∃ K, K = |H| + 1 := ⟨_, rfl⟩
  have HK : 0 < H + K := by have := neg_abs_le H; linarith
  have K0 : 0 < K := by have := abs_nonneg H; linarith
  have key := rowsAPCQ W hL (sub_nonneg.2 front) (u0 := fun ε => 1 + ε ^ 2) (u2 := fun ε => m + K * ε ^ 2) (by fun_prop) (by fun_prop) ?_ ?_
  · exact ⟨by simpa using key.1, by simpa using key.2.1⟩
  · have q4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(1 + ε ^ 2 + -b + (1 - J - c) / k * (m + K * ε ^ 2)) :=
      small (by fun_prop) (by simp; linarith)
    have q6 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + ε ^ 2 * (N + K) := small (by fun_prop) (by simpa using a0)
    have q1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a + ε ^ 2 * (1 + G * K) := small (by fun_prop) (by simpa using a0)
    have q9 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -((1 - c - k) / J) - K * ε ^ 2 := small (by fun_prop) (by simpa using I0)
    filter_upwards [q1, q4, q6, q9, self_mem_nhdsWithin] with ε p1 p4 p6 p9 (ε0 : 0 < ε)
    have ε2 : 0 < ε ^ 2 := pow_pos ε0 2
    have h2 := mul_pos ε2 HK
    have h9 := mul_nonpos_of_nonpos_of_nonneg I0.le ε2.le
    have hR := mul_pos (one_pos.trans R1) ε2
    have hKe : 0 < K * ε ^ 2 := mul_pos K0 ε2
    exact outlineQCPA W Vs (by linarith) (by rw [eu]; linear_combination p1) (by rw [er]; linarith) (neg_pos.1 p4) (by linarith)
      (by rw [ev]; linear_combination p6) (by rw [eb]; linarith) (by linarith)
  · show 0 < b * (m + K * (0 : ℝ) ^ 2 - m + a - 1 + (1 + (0 : ℝ) ^ 2))
    exact (mul_pos b0 a0).trans_eq (by ring)

/-- The conditions on the shape. `ell` is the place where the face `A E Q` turns. -/
structure Conditions (a b m i d f J c k H s0 s1 R ell : ℝ) : Prop where
  es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k
  hR : (1 - i) * R = f - d * s1
  hA : J * H + c * s0 + k = 1
  hH : i * H - d * s0 + f = 1
  hl : ell * (c + k - 1) = (b - m) * J
  s10 : 0 < s1
  K : 0 < b * (1 - i) - d * (a - 1)
  ck : 1 < c + k
  mb : m ≤ b
  uR : R * ell + b * s1 < m
  w4 : k * (1 - b) + (1 - J - c) * m < 0
  w0 : b * s0 ≤ H + m
  front : b * (J + k - 1) ≤ c * (a - 1 - m)
  hs : b * s0 < m
  hh : H * ell + b * s0 ≤ m

/-- **The row**, with the products of `o = C - D`, `p = P - D`, `g = Q - D`, and the older rows that are used with it. -/
theorem row {ell : ℝ} (W : Ring x U V a b m i d f J c k) (Cs : Conditions a b m i d f J c k H s0 s1 R ell) (hL : ¬ IsLocallyRupert (univ.image x))
    {oo op pp X Z : ℝ} (hoo : oo = ⟪x 2 - x 3, x 2 - x 3⟫) (hop : op = ⟪x 2 - x 3, x 5 - x 3⟫) (hpp : pp = ⟪x 5 - x 3, x 5 - x 3⟫)
    (hX : X = ⟪x 5 - x 3, x 6 - x 3⟫) (hZ : Z = ⟪x 2 - x 3, x 6 - x 3⟫) :
    (c * m + b * k) * (pp * Z - op * X) ≤ c * a * (pp * oo - op ^ 2) ∧ 0 < oo ∧ oo ≤ op ∧ oo ≤ Z ∧ 0 ≤ X ∧ X ≤ Z ∧ op < pp ∧ pp ≤ a * op ∧
      a * op ≤ (1 + ell) * pp ∧ 1 + ell < a := by
  obtain ⟨es, hR, hA, hH, hl, s10, K, ck, mb, uR, w4, w0, fr, hs, hh⟩ := Cs
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have J0 : 0 < J := i0.trans W.iJ
  have i1 : i < 1 := W.iJ.trans W.J1
  obtain ⟨G, hG⟩ : ∃ G, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  obtain ⟨N, hN⟩ : ∃ N, N * (i * b - d) = b * (1 - f) + d * (m - a) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 di).ne'⟩
  obtain ⟨R1, Vs, F1⟩ := faces W es hR hH hA hG hN
  have I0 : (1 - c - k) / J < 0 := div_neg_of_neg_of_pos (by linarith) J0
  have ell0 : 0 ≤ ell := nonneg_of_mul_nonneg_left (hl ▸ mul_nonneg (sub_nonneg.2 mb) J0.le) (by linarith)
  have Il : -((1 - c - k) / J) * ell = b - m := by
    rw [neg_mul, div_mul_eq_mul_div, neg_eq_iff_eq_neg, div_eq_iff J0.ne']; linear_combination -hl
  have n0 : b * s1 < m := by
    have := mul_nonneg (one_pos.trans R1).le ell0
    linarith
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * hR - es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 i1).ne')
  have an : m - b * s1 < a - 1 := by
    have h1 := mul_pos b0 (mul_pos (sub_pos.2 W.J1) (sub_pos.2 R1))
    have h2 : c * (b * s1) = b * ((1 - J) * R - k) := by rw [eR]; ring
    exact lt_of_mul_lt_mul_left (by linarith : c * (m - b * s1) < c * (a - 1)) c0.le
  have la : 1 + ell < a := by
    have := mul_le_mul_of_nonneg_right R1.le ell0
    linarith
  have v1 : 1 - f - i * (a - m) < (i * b - d) * s1 := by
    have e : (i * b - d) * s1 - (1 - f - i * (a - m)) = (1 - i) * (R - 1) + i * (a - 1 - (m - b * s1)) := by linear_combination -hR
    have h := add_pos (mul_pos (sub_pos.2 i1) (sub_pos.2 R1)) (mul_pos i0 (sub_pos.2 an))
    linarith
  have u4 : 0 < k * (ell + b) - (1 - J - c) * m := by
    have h1 : 1 - J - c < k := by linarith [W.iJ, W.J1]
    have h2 := mul_lt_mul_of_pos_right h1 m0
    have h3 := mul_le_mul_of_nonneg_left (show m ≤ ell + b by linarith) k0.le
    linarith
  -- the older rows
  have rU := (rowU W hL Vs ck mb hl uR u4).2
  obtain ⟨r1, r2⟩ := rim W hL Vs R1 I0 n0 mb w4 w0 fr
  have ao : view x 1 (-b) m = a • (x 2 - x 3) := by
    unfold view; rw [W.hm]; module
  have VP : view x (a - 1) b (-m) = a • ((x 5 - x 3) - (x 2 - x 3)) := by
    rw [smul_sub, ← ao]; unfold view; module
  have VQ : view x (-1) b (a - m) = a • ((x 6 - x 3) - (x 2 - x 3)) := by
    rw [smul_sub, ← ao]; unfold view; module
  have vw : ∀ w : ℝ, view x (-w) (-b) m = a • (x 2 - x 3) - (1 + w) • (x 5 - x 3) := fun w => by
    rw [← ao]; unfold view; module
  have aa := mul_pos a0 a0
  have oop : oo ≤ op := by
    rw [ao, VP, real_inner_smul_left, real_inner_smul_right, inner_sub_right, ← hop, ← hoo, ← mul_assoc] at r1
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right r1 aa)
  have ooZ : oo ≤ Z := by
    rw [ao, VQ, real_inner_smul_left, real_inner_smul_right, inner_sub_right, ← hZ, ← hoo, ← mul_assoc] at r2
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right r2 aa)
  have pU : a * op ≤ (1 + ell) * pp := by
    have e : view x ell b (-m) = -view x (-ell) (-b) m := by unfold view; module
    rw [e, vw, inner_neg_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← hop, ← hpp] at rU
    linarith
  -- the heights
  have gg : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  have q : ∀ v : ℝ, ∃ z : ℝ, v = z * ⟪x 6 - x 3, x 6 - x 3⟫ := fun v => ⟨_, (div_mul_cancel₀ v gg.ne').symm⟩
  obtain ⟨X', hX'⟩ := q ⟪x 5 - x 3, x 6 - x 3⟫
  obtain ⟨Z', hZ'⟩ := q ⟪x 2 - x 3, x 6 - x 3⟫
  obtain ⟨S, hS⟩ := q ⟪x 4 - x 3, x 6 - x 3⟫
  obtain ⟨X0', low, XZ', Z0', -, -, MS⟩ := ApexEdgeHeights.heights W ⟨hA, hH, es, s10, n0, v1, K⟩ hL hX' hZ' hS
  have X0 : 0 ≤ X := by rw [hX, hX']; exact mul_nonneg X0' gg.le
  have XZ : X ≤ Z := by rw [hX, hX', hZ, hZ']; exact mul_le_mul_of_nonneg_right XZ' gg.le
  have Z0 : 0 < Z := by rw [hZ, hZ']; exact mul_pos Z0' gg
  have o0 : 0 < oo := by
    rw [hoo]
    refine real_inner_self_pos.2 fun h => ?_
    rw [hZ, h, inner_zero_left] at Z0
    exact Z0.false
  have pp0 : 0 < pp := by
    have := mul_pos a0 (o0.trans_le oop)
    exact pos_of_mul_pos_right (this.trans_le pU) (by linarith)
  have opp : op < pp := by
    have := mul_lt_mul_of_pos_right la pp0
    exact lt_of_mul_lt_mul_left (pU.trans_lt this) a0.le
  have bM : b * ⟪x 4 - x 3, x 5 - x 3⟫ = pp + m * X - a * op := by
    have h := (W.ev (x 5 - x 3)).1
    rw [real_inner_comm (x 2 - x 3), real_inner_comm (x 4 - x 3), ← hop, ← hpp, ← hX] at h
    linarith
  have ppa : pp ≤ a * op := by
    rw [← hX] at MS
    have h1 := mul_le_mul_of_nonneg_left MS b0.le
    have h2 : 0 ≤ (m - b * S) * X := mul_nonneg ((mul_nonneg (by linarith) X0').trans low) X0
    linarith
  -- the view at which `P` is as high as `D`
  obtain ⟨w, hw⟩ : ∃ w, (1 + w) * pp = a * op := ⟨a * op / pp - 1, by rw [add_sub_cancel, div_mul_cancel₀ _ pp0.ne']⟩
  have w00 : 0 ≤ w := by
    have : 1 * pp ≤ (1 + w) * pp := by rw [hw, one_mul]; exact ppa
    linarith [le_of_mul_le_mul_right this pp0]
  have wl : w ≤ ell := by
    have : (1 + w) * pp ≤ (1 + ell) * pp := by rw [hw]; exact pU
    linarith [le_of_mul_le_mul_right this pp0]
  have hP : ∀ t : ℝ, ⟪view x (-t) (-b) m, x 5 - x 3⟫ = (w - t) * pp := fun t => by
    rw [vw, inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← hop, ← hpp]; linear_combination -hw
  have A0 : ⟪view x (-w) (-b) m, x 0 - x 5⟫ ≤ 0 := by
    rcases w00.eq_or_lt with h | wp
    · rw [← h, neg_zero]; exact atZero W hL Vs F1 I0 mb hs
    by_contra! pos
    have qA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪view x (-(w - ε)) (-b) m, x 0 - x 5⟫ :=
      small (by unfold view; fun_prop) (by simpa using pos)
    have qw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < w - ε := small (by fun_prop) (by simpa using wp)
    obtain ⟨ε, ⟨pA, pw⟩, ε0⟩ := ((qA.and qw).and self_mem_nhdsWithin).exists
    replace ε0 : 0 < ε := ε0
    have lw : w - ε < ell := by linarith
    refine not_le.2 pA (pentagon W hL Vs F1 mb pw ?_ ?_ ?_ ?_)
    · have := mul_lt_mul_of_pos_left lw (one_pos.trans R1)
      linarith
    · refine lt_of_mul_lt_mul_left (a := ell) ?_ ell0
      have h1 := mul_pos (sub_pos.2 lw) (sub_pos.2 hs)
      have h2 := mul_le_mul_of_nonneg_left hh pw.le
      linarith
    · rw [← Il]; exact mul_lt_mul_of_pos_left lw (neg_pos.2 I0)
    · rw [hP]; exact mul_pos (by linarith) pp0
  have A1 : ⟪view x (-w) (-b) m, x 0 - x 3⟫ ≤ 0 := by
    have e : x 0 - x 3 = (x 0 - x 5) + (x 5 - x 3) := by abel
    rw [e, inner_add_right, hP]; linarith
  have eA : b • (x 0 - x 3) = (b * J + c) • (x 5 - x 3) + (c * m + b * k) • (x 6 - x 3) - (c * a) • (x 2 - x 3) := by
    have h : (c * a) • (x 2 - x 3) = c • view x 1 (-b) m := by rw [ao, mul_smul]
    rw [h, W.hA]; unfold view; module
  have A2 : (c * m + b * k) * (a * Z - (1 + w) * X) ≤ c * a * (a * oo - (1 + w) * op) := by
    have h := mul_nonpos_of_nonneg_of_nonpos b0.le A1
    have hP' := hP w
    rw [← real_inner_smul_right, eA, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hP', vw] at h
    rw [inner_sub_left (a • _) ((1 + w) • _), inner_sub_left (a • _) ((1 + w) • _)] at h
    simp only [real_inner_smul_left] at h
    rw [real_inner_comm (x 2 - x 3) (x 5 - x 3), ← hZ, ← hX, ← hoo, ← hop] at h
    linarith
  refine ⟨?_, o0, oop, ooZ, X0, XZ, opp, ppa, pU, la⟩
  refine le_of_mul_le_mul_left ?_ a0
  have h := mul_le_mul_of_nonneg_left A2 pp0.le
  linear_combination h + ((c * m + b * k) * X - c * a * op) * hw

/-- The row without the metric: the third coordinate of the vertex `A` is bounded. -/
theorem bound {oo op pp X Z A M : ℝ} (A0 : 0 ≤ A) (o0 : 0 < oo) (oop : oo ≤ op) (ooZ : oo ≤ Z) (XZ : X ≤ Z) (opp : op < pp)
    (h : M * (pp * Z - op * X) ≤ A * (pp * oo - op ^ 2)) : M ≤ A := by
  have op0 : 0 < op := o0.trans_le oop
  have h1 := mul_pos (sub_pos.2 opp) (o0.trans_le ooZ)
  have h2 := mul_nonneg op0.le (sub_nonneg.2 XZ)
  have h3 := mul_nonneg (sub_pos.2 opp).le (sub_nonneg.2 ooZ)
  have h4 := mul_nonneg op0.le (sub_nonneg.2 oop)
  have h5 : A * (pp * oo - op ^ 2) ≤ A * (pp * Z - op * X) := mul_le_mul_of_nonneg_left (by linarith) A0
  exact le_of_mul_le_mul_right (h.trans h5) (by linarith)

/-- The row in the numbers `q`, `l`, `sigma`, `L`, with `n = m + b k / c`. -/
theorem letters {a c n oo op pp X Z q l σ L : ℝ} (c0 : 0 < c) (op0 : 0 < op) (Z0 : 0 < Z) (hq : q * Z = op - oo) (hl : l * Z = Z - X)
    (hσ : σ * Z = Z - oo) (hL : L * op = pp - op) (h : c * n * (pp * Z - op * X) ≤ c * a * (pp * oo - op ^ 2)) :
    a * (q + σ * L) + n * l ≤ (a - n) * L := by
  refine le_of_mul_le_mul_right ?_ (mul_pos c0 (mul_pos Z0 op0))
  have e : (a - n) * L * (c * (Z * op)) - (a * (q + σ * L) + n * l) * (c * (Z * op))
      = c * a * (pp * oo - op ^ 2) - c * n * (pp * Z - op * X) := by
    linear_combination (c * (a - n) * Z - c * a * (Z - oo)) * hL - c * a * op * hq - c * a * (L * op) * hσ - c * n * op * hl
  linarith

/-- **The row of the views in the plane of `P C D`**, for a solid that is not locally Rupert. The numbers `q`, `l`, `σ`, `L` are quotients of products. -/
theorem row_letters {ell n q l σ L : ℝ} (W : Ring x U V a b m i d f J c k) (Cs : Conditions a b m i d f J c k H s0 s1 R ell)
    (hL : ¬ IsLocallyRupert (univ.image x)) (hn : n = m + b * k / c)
    (hq : q * ⟪x 2 - x 3, x 6 - x 3⟫ = ⟪x 2 - x 3, x 5 - x 3⟫ - ⟪x 2 - x 3, x 2 - x 3⟫)
    (hl : l * ⟪x 2 - x 3, x 6 - x 3⟫ = ⟪x 2 - x 3, x 6 - x 3⟫ - ⟪x 5 - x 3, x 6 - x 3⟫)
    (hσ : σ * ⟪x 2 - x 3, x 6 - x 3⟫ = ⟪x 2 - x 3, x 6 - x 3⟫ - ⟪x 2 - x 3, x 2 - x 3⟫)
    (hLL : L * ⟪x 2 - x 3, x 5 - x 3⟫ = ⟪x 5 - x 3, x 5 - x 3⟫ - ⟪x 2 - x 3, x 5 - x 3⟫) :
    n ≤ a ∧ a * (q + σ * L) + n * l ≤ (a - n) * L := by
  obtain ⟨h, o0, oop, ooZ, -, XZ, opp, -, -, -⟩ := row W Cs hL rfl rfl rfl rfl rfl
  have c0 := W.c0
  have e : c * m + b * k = c * n := by rw [hn]; field_simp
  rw [e] at h
  refine ⟨?_, letters c0 (o0.trans_le oop) (o0.trans_le ooZ) hq hl hσ hLL h⟩
  exact le_of_mul_le_mul_left (bound (mul_pos c0 W.pos.1).le o0 oop ooZ XZ opp h) c0

/-- **A condition on the shape alone.** -/
theorem solid {ell : ℝ} (W : Ring x U V a b m i d f J c k) (Cs : Conditions a b m i d f J c k H s0 s1 R ell) (test : c * a < c * m + b * k) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨h, o0, oop, ooZ, -, XZ, opp, -, -, -⟩ := row W Cs hL rfl rfl rfl rfl rfl
  exact not_le.2 test (bound (mul_pos W.c0 W.pos.1).le o0 oop ooZ XZ opp h)

end ViewsOnAnApexFace

open ViewsOnAnApexFace in
theorem bipyramidViewsInPlaneOfApexFaceLocally : BipyramidViewsInPlaneOfApexFaceLocally := by
  intro x U V a b m i d f J c k H s0 s1 R ell a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hm hA hB c0 d0 iJ J1 es hR hH1 hH2 hl s10 K ck mb uR w4 w0 front hs hh test A
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  exact solid (W.map A) ⟨es, hR, hH1, hH2, hl, s10, K, ck, mb, uR, w4, w0, front, hs, hh⟩ test

local macro "face" : tactic => `(tactic| (
  intro i hi j
  fin_cases hi <;> fin_cases j <;> refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [PiLp.inner_apply, Fin.sum_univ_three] at h ⊢ <;> norm_num))

local macro "vec" : tactic => `(tactic| (
  ext t
  fin_cases t <;> simp <;> norm_num))

/-- A shape for the theorem: the hypotheses hold together. -/
example : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A ((![!₂[(1/5), (4/5), (9/10)], !₂[(1/11), (-2/11), (51/44)], !₂[(4/21), (-16/21), (2/3)], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]] : Fin 7 → ℝ³) j)) :=
  bipyramidViewsInPlaneOfApexFaceLocally _ ![!₂[1, (1/10), (4/5)], !₂[1, (-307/704), (63/88)], !₂[0, (-7/8), (-1)], !₂[0, 0, (-1)], !₂[1, 1, 0]]
    ![!₂[(-1), (3/8), 1], !₂[(-1), (-1/3), (4/21)], !₂[(-1), (-1/4), 0], !₂[(-1), 0, 0], !₂[(-1), (2/7), (2/7)]]
    (21/4) (4) (7/2) (1/11) (2/11) (51/44) (1/5) (4/5) (9/10) (-1) (3/8) (1/8) (5/4) (1/7)
    (by face) (by face) (by face) (by face) (by face) (by face) (by face) (by face) (by face) (by face)
    (by vec) (by vec) (by vec)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MinimalityExtra
