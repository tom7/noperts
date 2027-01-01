module

public import MinimalityExtra.OneLabel
public import MinimalityExtra.PentagonalBipyramid.Statements2

/-!
# A bipyramid over a pentagon: two mirror labels

Proof of `BipyramidWithTwoMirrorLabelsLocally`.

The pentagon is `0 1 2 3 4`, the apices are `5` and `6`. `p`, `e`, `g` are the vectors from `3` to `5`, `4`, `6`. The second numbering is `x ∘ ![3, 2, 1, 0, 4, 6, 5]`.

- `one`: the face values of one labeled numbering.
- `change`: comparing the two numberings.
- `angle`, `couple`: the heights of `ApexEdgeHeights` in both numberings give `e·p < e·g` in both.
- `ring_row`, `second_row`: two of the three shadow rows; the third is `OneLabel.upper_row`.
- `finish`: the three rows contradict each other.
- `exX`: a solid that satisfies all hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace TwoMirrorLabels

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of)
open SweepThroughAFace (view inner_view Values)
open PlaneThroughTwoEdges (Bip)
open AnglesOfABipyramid (bip_of)

variable {x y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k s1 R H s0 G N a' b' m' i' d' f' J' c' k' s1' R' H' s0' G' N' : ℝ}

/-- The face values of one labeled numbering. -/
structure Side (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k s1 R H s0 G N : ℝ) : Prop where
  W : Ring x U V a b m i d f J c k
  Vs : Values x U V a b m i d f J c k s1 R H s0 G N
  nums : ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1
  es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k
  s10 : 0 < s1
  R1 : 1 < R
  Ru : R * ((m * G + 1 - a) / b) < s1
  u0 : 0 ≤ (m * G + 1 - a) / b
  ev1 : (N + m - a) / b * (i * b - d) = 1 - f - i * (a - m)
  v0 : (N + m - a) / b ≤ 0
  C3 : N = a - m + b * ((N + m - a) / b)
  δ0 : d + 1 < i + f

theorem one (W : Ring x U V a b m i d f J c k) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 < s1) (n0 : b * s1 < m)
    (hu : (a - 1) * f ≤ (1 - i) * m) (hv : i * (m - a + 1) ≤ f - 1 + i) (δ0 : d + 1 < i + f) : ∃ R H s0 G N : ℝ, Side x U V a b m i d f J c k s1 R H s0 G N := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have d0 := W.d0
  have c0 := W.c0
  have J1 := W.J1
  have i1 : i < 1 := W.iJ.trans J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have f0 : 0 < f := by linarith
  have ev := W.ev
  have sh : ∀ (n : ℝ³) (p q : Fin 7), ⟪n, x p - x q⟫ = ⟪n, x p - x 3⟫ - ⟪n, x q - x 3⟫ := fun n p q => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨(f - d * s1) / (1 - i), mul_div_cancel₀ _ j0.ne'⟩
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * hR - es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
  have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))
  have R0 : 0 < R := by
    have eR2 : R * (c * (1 - i) + d * (1 - J)) = c * f + d * k := by linear_combination c * hR + d * eR
    have h : 0 < R * (c * (1 - i) + d * (1 - J)) := eR2 ▸ add_pos (mul_pos c0 f0) (mul_pos d0 k0)
    exact pos_of_mul_pos_left h D0.le
  -- the face `015`
  obtain ⟨g0, hg0⟩ : ∃ z, z = ⟪U 0, x 6 - x 3⟫ := ⟨_, rfl⟩
  obtain ⟨p0, hp0⟩ : ∃ z, z = ⟪U 0, x 5 - x 3⟫ := ⟨_, rfl⟩
  obtain ⟨e0, he0⟩ : ∃ z, z = ⟪U 0, x 4 - x 3⟫ := ⟨_, rfl⟩
  have pp : 0 < p0 := hp0 ▸ off' W.a0 5 3
  have lv : ∀ j : Fin 7, j ∈ ({0, 1, 5} : Finset (Fin 7)) → ⟪U 0, x j - x 3⟫ = p0 := fun j hj => by
    have := on W.a0 j 5 hj
    rw [sh, ← hp0] at this; linarith
  have A1 : J * p0 + c * e0 + k * g0 = p0 := by
    have e := (ev (U 0)).2.1
    rw [lv 0 (by decide), ← hp0, ← he0, ← hg0] at e; linarith
  have B1 : i * p0 - d * e0 + f * g0 = p0 := by
    have e := (ev (U 0)).2.2
    rw [lv 1 (by decide), ← hp0, ← he0, ← hg0] at e; linarith
  have he : e0 = s1 * g0 := by
    have h : (c * (1 - i) + d * (1 - J)) * (e0 - s1 * g0) = 0 := by linear_combination (1 - i) * A1 - (1 - J) * B1 - g0 * es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left D0.ne')
  have hp : p0 = R * g0 := by
    have h : (1 - i) * (p0 - R * g0) = 0 := by linear_combination -B1 - d * he - g0 * hR
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left j0.ne')
  have t0 : 0 < g0 := pos_of_mul_pos_right (hp ▸ pp) R0.le
  have R1 : 1 < R := by
    have h1 : ⟪U 0, x 6 - x 5⟫ < 0 := off W.a0 6 5
    rw [sh, ← hg0, ← hp0, hp] at h1
    exact lt_of_mul_lt_mul_right (a := g0) (by linarith) t0.le
  have nR : m - b * s1 < (a - 1) * R := by
    have h1 : ⟪U 0, x 2 - x 5⟫ < 0 := off W.a0 2 5
    rw [sh, ← hp0] at h1
    have e := (ev (U 0)).1
    rw [← hp0, ← he0, ← hg0, he] at e
    have h2 : a * ⟪U 0, x 2 - x 3⟫ < a * p0 := mul_lt_mul_of_pos_left (by linarith) a0
    have h3 : (m - b * s1) * g0 < ((a - 1) * R) * g0 := by
      have : a * p0 = a * (R * g0) := by rw [hp]
      linarith
    exact lt_of_mul_lt_mul_right h3 t0.le
  have β0 : 0 < a - 1 := pos_of_mul_pos_left ((sub_pos.2 n0).trans nR) R0.le
  have jm : (a - 1) * f ≤ (1 - i) * m := hu
  have K : d * (a - 1) < b * (1 - i) := by
    have h : m * (b * (1 - i) - d * (a - 1)) - (a - 1) * (b * f - d * m) = b * ((1 - i) * m - (a - 1) * f) := by ring
    have h1 : 0 < m * (b * (1 - i) - d * (a - 1)) := by
      linarith [mul_pos β0 L0, mul_nonneg b0.le (sub_nonneg.2 jm)]
    exact sub_pos.1 (pos_of_mul_pos_right h1 m0.le)
  obtain ⟨-, -, H, s0, G, N, e1, e2, Vs0, G0⟩ := OneLabel.faces W es hR
  have Vs : Values x U V a b m i d f J c k s1 R H s0 G N := ⟨Vs0, G0 K⟩
  obtain ⟨u, hu'⟩ : ∃ z, z = (m * G + 1 - a) / b := ⟨_, rfl⟩
  have bu : b * u = m * G + 1 - a := by rw [hu', mul_div_cancel₀ _ b0.ne']
  have B : x 1 - x 3 = view x i (-d) f := by rw [view, W.hB]; module
  have fG : i - d * u + f * G = 1 := by
    obtain ⟨p, p0', h⟩ := Vs.u1
    have e : ⟪U 1, x 1 - x 3⟫ = ⟪U 1, view x 1 0 0⟫ := by
      have h1 := on W.a1 1 5
      rw [inner_sub_right] at h1
      simp only [view, one_smul, zero_smul, add_zero, inner_sub_right]
      linarith
    rw [B, h, h, ← hu'] at e
    have e' := mul_left_cancel₀ p0'.ne' e
    linear_combination e'
  have eN : i * N - d * ((N + m - a) / b) + f = 1 := by
    obtain ⟨p, p0', h⟩ := Vs.v1
    have e : ⟪V 1, x 1 - x 3⟫ = ⟪V 1, view x 0 0 1⟫ := by
      have h1 := on W.b1 1 6
      rw [inner_sub_right] at h1
      simp only [view, one_smul, zero_smul, zero_add, inner_sub_right]
      linarith
    rw [B, h, h] at e
    have e' := mul_left_cancel₀ p0'.ne' e
    linear_combination e'
  have uL : u * (b * f - d * m) = (1 - i) * m - (a - 1) * f := by linear_combination f * bu + m * fG
  have u0 : 0 ≤ u := nonneg_of_mul_nonneg_left (b := b * f - d * m) (uL ▸ sub_nonneg.2 jm) L0
  have Ru : R * u < s1 := by
    have h : (b * f - d * m) * (s1 - R * u) = f * ((a - 1) * R - (m - b * s1)) := by linear_combination (-R) * uL + (-m) * hR
    have h1 : 0 < (b * f - d * m) * (s1 - R * u) := h ▸ mul_pos f0 (sub_pos.2 nR)
    exact sub_pos.1 (pos_of_mul_pos_right h1 L0.le)
  have ib : 0 < i * b - d := sub_pos.2 di
  have ev1 : (N + m - a) / b * (i * b - d) = 1 - f - i * (a - m) := by
    have h3 : (N + m - a) / b * b = N + m - a := div_mul_cancel₀ _ b0.ne'
    linear_combination eN + i * h3
  have v0 : (N + m - a) / b ≤ 0 := by
    refine le_of_mul_le_mul_right ?_ ib
    rw [zero_mul, ev1]; linarith
  have v1 : 1 - f - i * (a - m) < (i * b - d) * s1 := lt_of_le_of_lt (by linarith) (mul_pos ib s10)
  have C3 : N = a - m + b * ((N + m - a) / b) := by
    rw [mul_div_cancel₀ _ b0.ne']; ring
  exact ⟨R, H, s0, G, N, W, Vs, ⟨e1, e2, es, s10, n0, v1, sub_pos.2 K⟩, es, s10, R1, hu' ▸ Ru, hu' ▸ u0, ev1, v0, C3, δ0⟩

/-- Coordinates in an independent triple are unique. -/
theorem coeff {p e g : ℝ³} {α β γ : ℝ} (Δ : det3 p e g ≠ 0) (h : α • p + β • e + γ • g = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  have h1 : det3 (α • p + β • e + γ • g) e g = α * det3 p e g := by
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : det3 p (α • p + β • e + γ • g) g = β * det3 p e g := by
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h3 : det3 p e (α • p + β • e + γ • g) = γ * det3 p e g := by
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [h] at h1 h2 h3
  have z : det3 0 e g = 0 ∧ det3 p 0 g = 0 ∧ det3 p e 0 = 0 := by simp [det3]
  rw [z.1] at h1
  rw [z.2.1] at h2
  rw [z.2.2] at h3
  exact ⟨(mul_eq_zero.1 h1.symm).resolve_right Δ, (mul_eq_zero.1 h2.symm).resolve_right Δ, (mul_eq_zero.1 h3.symm).resolve_right Δ⟩

/-- **Which numbering to use.** -/
theorem pick {a b m i d f J c k i' d' f' : ℝ} (a0 : 0 < a) (d0 : 0 < d) (Jc : 1 < J + c) (h0 : 0 < J + c + k - 1) (δ0 : 0 < i + f - d - 1) (δ0' : 0 < i' + f' - d' - 1)
    (M : a + b - 1 - m = a * (i' + f' - d' - 1) * (J + c + k - 1)) (q : m / a = i' - (i' + f' - d' - 1) * k)
    (h : (J + c + k - 1) * (i' + f' - d' - 1) * i ≤ (i + f - d - 1) * i') : (a + b - 1) * (1 - f) ≤ m * (i - d) := by
  obtain ⟨δ', hδ'⟩ : ∃ z, z = i' + f' - d' - 1 := ⟨_, rfl⟩
  rw [← hδ'] at M q h δ0'
  have em : m = a * (i' - δ' * k) := by rw [← q, mul_div_cancel₀ _ a0.ne']
  have h1 : (J + c + k - 1) * (1 - f) + k * (i + f - d - 1) ≤ (J + c + k - 1) * i := by
    linarith [mul_pos h0 d0, mul_pos (sub_pos.2 Jc) δ0]
  have h2 : δ' * ((J + c + k - 1) * (1 - f) + k * (i + f - d - 1)) - i' * (i + f - d - 1) ≤ 0 := by
    have := mul_le_mul_of_nonneg_left h1 δ0'.le
    linarith
  have e : (a + b - 1) * (1 - f) - m * (i - d) = a * (δ' * ((J + c + k - 1) * (1 - f) + k * (i + f - d - 1)) - i' * (i + f - d - 1)) := by
    linear_combination (1 - f) * M - (i + f - d - 1) * em
  have := mul_nonpos_of_nonneg_of_nonpos a0.le h2
  linarith

theorem change (S : Side x U V a b m i d f J c k s1 R H s0 G N) (S' : Side y ![V 2, V 1, V 0, V 4, V 3] ![U 2, U 1, U 0, U 4, U 3] a' b' m' i' d' f' J' c' k' s1' R' H' s0' G' N')
    (hy : y = x ∘ ![3, 2, 1, 0, 4, 6, 5]) :
    (J' * (J + c + k - 1) = k ∧ k' * (J + c + k - 1) = J ∧ c' * (J + c + k - 1) = c ∧ 0 < J + c + k - 1) ∧
      (1 / a = f' - (i' + f' - d' - 1) * J ∧ m / a = i' - (i' + f' - d' - 1) * k) ∧
      (1 < J + c ∧ b < 1 ∧ 1 < b * J + c ∧ a + b - 1 - m = a * (i' + f' - d' - 1) * (J + c + k - 1) ∧ m < a - 1 + b ∧ J * m < k ∧ (N + m - a) / b < 0) := by
  have W := S.W
  have W' := S'.W
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have c0' := W'.c0
  have J1 := W.J1
  have J0 : 0 < J := i0.trans W.iJ
  have y0 : y 0 = x 3 := by rw [hy]; rfl
  have y1 : y 1 = x 2 := by rw [hy]; rfl
  have y2 : y 2 = x 1 := by rw [hy]; rfl
  have y3 : y 3 = x 0 := by rw [hy]; rfl
  have y4 : y 4 = x 4 := by rw [hy]; rfl
  have y5 : y 5 = x 6 := by rw [hy]; rfl
  have y6 : y 6 = x 5 := by rw [hy]; rfl
  obtain ⟨p, hp⟩ : ∃ z, z = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ z, z = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ z, z = x 6 - x 3 := ⟨_, rfl⟩
  have eA : x 0 - x 3 = J • p + c • e + k • g := by rw [hp, he, hg]; exact W.hA
  have eB : x 1 - x 3 = i • p - d • e + f • g := by rw [hp, he, hg]; exact W.hB
  have eC : x 2 - x 3 = a⁻¹ • (p - b • e + m • g) := by
    rw [eq_inv_smul_iff₀ a0.ne', hp, he, hg]
    conv_rhs => rw [W.hm]
    module
  rw [← hp, ← he, ← hg] at Δ
  have p' : y 5 - y 3 = g - (x 0 - x 3) := by rw [y5, y3, hg]; abel
  have e' : y 4 - y 3 = e - (x 0 - x 3) := by rw [y4, y3, he]; abel
  have g' : y 6 - y 3 = p - (x 0 - x 3) := by rw [y6, y3, hp]; abel
  have A' : y 0 - y 3 = -(x 0 - x 3) := by rw [y0, y3]; abel
  have B' : y 1 - y 3 = (x 2 - x 3) - (x 0 - x 3) := by rw [y1, y3]; abel
  -- the frame change
  have E1 := W'.hA
  rw [A', p', e', g'] at E1
  obtain ⟨s, hs⟩ : ∃ z, z = J' + c' + k' - 1 := ⟨_, rfl⟩
  have E2 : (s * J - k') • p + (s * c - c') • e + (s * k - J') • g = 0 := by
    have h : (s * J - k') • p + (s * c - c') • e + (s * k - J') • g =
        -(x 0 - x 3) - (J' • (g - (x 0 - x 3)) + c' • (e - (x 0 - x 3)) + k' • (p - (x 0 - x 3))) := by
      rw [eA, hs]; module
    rw [h, ← E1, sub_self]
  obtain ⟨z1, z2, z3⟩ := coeff Δ E2
  have sh : s * (J + c + k - 1) = 1 := by linear_combination z1 + z2 + z3 - hs
  have s0' : 0 < s := pos_of_mul_pos_left (b := c) (by linarith) c0.le
  have h0 : 0 < J + c + k - 1 := pos_of_mul_pos_right (by rw [sh]; exact one_pos) s0'.le
  have J'e : J' * (J + c + k - 1) = k := by linear_combination (-(J + c + k - 1)) * z3 + k * sh
  have k'e : k' * (J + c + k - 1) = J := by linear_combination (-(J + c + k - 1)) * z1 + J * sh
  have c'e : c' * (J + c + k - 1) = c := by linear_combination (-(J + c + k - 1)) * z2 + c * sh
  have Jc : 1 < J + c := by
    have h1 : J' * (J + c + k - 1) < 1 * (J + c + k - 1) := mul_lt_mul_of_pos_right W'.J1 h0
    linarith
  -- the face `236` is the face `015` of the second numbering
  have s1'1 : s1' < 1 := S'.Vs.ss.trans S'.Vs.s01
  have hbs : b * (J + (1 - J) * s1') = 1 - c + c * s1' := by
    obtain ⟨t, t0, h⟩ := S'.Vs.u0
    have z : ⟪V 2, view y 0 1 (-s1')⟫ = 0 := by
      have := h 0 1 (-s1')
      change ⟪V 2, view y 0 1 (-s1')⟫ = _ at this
      rw [this]; ring
    have ev : view y 0 1 (-s1') = view x (-J - s1' * (1 - J)) (1 - c + s1' * c) (-k + s1' * k) := by
      rw [view, view, e', g', eA, ← hp, ← he, ← hg]; module
    obtain ⟨t2, t20, h2⟩ := S.Vs.v2
    rw [ev, h2] at z
    have z' := (mul_eq_zero.1 z).resolve_left t20.ne'
    have b1 := b0.ne'
    field_simp at z'
    linear_combination z'
  have den : 0 < J + (1 - J) * s1' := add_pos J0 (mul_pos (sub_pos.2 J1) S'.s10)
  have b1 : b < 1 := by
    have h : (b - 1) * (J + (1 - J) * s1') = -((J + c - 1) * (1 - s1')) := by linear_combination hbs
    have : (b - 1) * (J + (1 - J) * s1') < 0 := h ▸ neg_neg_of_pos (mul_pos (by linarith) (sub_pos.2 s1'1))
    exact sub_neg.1 (neg_of_mul_neg_left this den.le)
  have bJ : 1 < b * J + c := by
    have h : (b * J + c - 1) * (J + (1 - J) * s1') = (J + c - 1) * s1' := by linear_combination J * hbs
    have : 0 < (b * J + c - 1) * (J + (1 - J) * s1') := h ▸ mul_pos (by linarith) S'.s10
    have := pos_of_mul_pos_left this den.le
    linarith
  -- the vertex `1` of the second numbering is `2`
  obtain ⟨δ', hδ'⟩ : ∃ z, z = i' + f' - d' - 1 := ⟨_, rfl⟩
  have δ'0 : 0 < δ' := by have := S'.δ0; linarith
  have E3 := W'.hB
  rw [B', p', e', g'] at E3
  have E4 : (1 / a - (f' - δ' * J)) • p + (-(b / a) - (-d' - δ' * c)) • e + (m / a - (i' - δ' * k)) • g = 0 := by
    have h : (1 / a - (f' - δ' * J)) • p + (-(b / a) - (-d' - δ' * c)) • e + (m / a - (i' - δ' * k)) • g =
        ((x 2 - x 3) - (x 0 - x 3)) - (i' • (g - (x 0 - x 3)) - d' • (e - (x 0 - x 3)) + f' • (p - (x 0 - x 3))) := by
      rw [eA, eC, hδ']; module
    rw [h, ← E3, sub_self]
  obtain ⟨w1, w2, w3⟩ := coeff Δ E4
  have q1 : 1 / a = f' - δ' * J := sub_eq_zero.1 w1
  have q2 : b / a = d' + δ' * c := by linarith
  have q3 : m / a = i' - δ' * k := sub_eq_zero.1 w3
  have M : a + b - 1 - m = a * δ' * (J + c + k - 1) := by
    have h : 1 + b / a - 1 / a - m / a = δ' * (J + c + k - 1) := by rw [q1, q2, q3, hδ']; ring
    have a1 := a0.ne'
    field_simp at h
    linear_combination h
  have M0 : m < a - 1 + b := by
    have := mul_pos (mul_pos a0 δ'0) h0
    linarith
  have km : J * m < k := by
    have La' : 0 < (1 - J') * f' - (1 - i') * k' := S'.es ▸ mul_pos S'.s10 (add_pos (mul_pos W'.c0 (sub_pos.2 (W'.iJ.trans W'.J1))) (mul_pos W'.d0 (sub_pos.2 W'.J1)))
    have k0' : 0 < k' := W'.pos.2.2.2.1
    have i0' : 0 < i' := W'.pos.2.2.2.2.1
    have fk : k' < f' := by
      refine lt_of_mul_lt_mul_left (a := 1 - J') ?_ (sub_pos.2 W'.J1).le
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [W'.iJ]) k0'.le) (sub_pos.1 La')
    have h1 : J * i' < k * f' := by
      have h2 : J * i' < J * J' := mul_lt_mul_of_pos_left W'.iJ J0
      have h3 : k * k' < k * f' := mul_lt_mul_of_pos_left fk k0
      have h4 : J * J' = k * k' := by
        have : (J * J' - k * k') * (J + c + k - 1) = 0 := by linear_combination J * J'e - k * k'e
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right h0.ne')
      linarith
    have h5 : (k - J * m) / a = k * f' - J * i' := by
      have h6 : (k - J * m) / a = k * (1 / a) - J * (m / a) := by ring
      rw [h6, q1, q3]; ring
    have h7 : 0 < (k - J * m) / a := h5 ▸ sub_pos.2 h1
    have := mul_pos h7 a0
    rw [div_mul_cancel₀ _ a0.ne'] at this
    linarith
  -- `v < 0`
  have v0 : (N + m - a) / b < 0 := by
    rcases S.v0.lt_or_eq with h | h
    · exact h
    exfalso
    have N0 : 0 < N := by
      have := S.C3
      rw [h, mul_zero, add_zero] at this
      linarith
    obtain ⟨t, t0, h1⟩ := S'.Vs.u1
    have z : ⟪V 1, view y 0 1 0⟫ = t * ((m' * G' + 1 - a') / b') := by
      have := h1 0 1 0
      change ⟪V 1, view y 0 1 0⟫ = _ at this
      rw [this]; ring
    have ev : view y 0 1 0 = view x (-J) (1 - c) (-k) := by
      rw [view, view, e', eA, ← hp, ← he, ← hg]; module
    obtain ⟨t2, t20, h2⟩ := S.Vs.v1
    rw [ev, h2, h] at z
    have l : t2 * (N * -J + 0 * (1 - c) + -k) < 0 := mul_neg_of_pos_of_neg t20 (by linarith [mul_pos N0 J0])
    have r : 0 ≤ t * ((m' * G' + 1 - a') / b') := mul_nonneg t0.le S'.u0
    linarith
  subst hδ'
  exact ⟨⟨J'e, k'e, c'e, h0⟩, ⟨q1, q3⟩, Jc, b1, bJ, M, M0, km, v0⟩

/-- **The angle at the edge `36`.** With `g' = x 5 - x 0` and `w = x 5 - x 6`, the number `-g·g'` is positive, smaller in square than `g² g'²`, and the angle inequality of `ApexEdgeHeights` becomes
`0 < (w·g') g² + (-g·g') (w·g)`. -/
theorem angle (S : Side x U V a b m i d f J c k s1 R H s0 G N) (hL : ¬ IsLocallyRupert (univ.image x)) :
    0 < -⟪x 6 - x 3, x 5 - x 0⟫ ∧ ⟪x 6 - x 3, x 5 - x 0⟫ ^ 2 < ⟪x 6 - x 3, x 6 - x 3⟫ * ⟪x 5 - x 0, x 5 - x 0⟫ ∧
      0 < ⟪x 5 - x 6, x 5 - x 0⟫ * ⟪x 6 - x 3, x 6 - x 3⟫ + (-⟪x 6 - x 3, x 5 - x 0⟫) * ⟪x 5 - x 6, x 6 - x 3⟫ ∧
      ⟪x 4 - x 3, x 6 - x 3⟫ < ⟪x 6 - x 3, x 6 - x 3⟫ ∧
      (⟪x 5 - x 6, x 6 - x 3⟫ < 0 → ⟪x 4 - x 3, x 5 - x 3⟫ < ⟪x 4 - x 3, x 6 - x 3⟫ ∧ ⟪x 6 - x 3, x 5 - x 3⟫ < ⟪x 6 - x 3, x 6 - x 3⟫) := by
  have W := S.W
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have J1 := W.J1
  obtain ⟨p, hp⟩ : ∃ z, z = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ z, z = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ z, z = x 6 - x 3 := ⟨_, rfl⟩
  have eA : x 0 - x 3 = J • p + c • e + k • g := by rw [hp, he, hg]; exact W.hA
  have g' : x 5 - x 0 = (1 - J) • p - c • e - k • g := by
    rw [show x 5 - x 0 = (x 5 - x 3) - (x 0 - x 3) by abel, eA, ← hp]; module
  have w : x 5 - x 6 = p - g := by rw [hp, hg]; abel
  rw [← hp, ← he, ← hg] at Δ ⊢
  obtain ⟨o, ho⟩ : ∃ z, z = x 5 - x 0 := ⟨_, rfl⟩
  rw [← ho] at g' ⊢
  have G0 : 0 < ⟪g, g⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  obtain ⟨X, hX⟩ : ∃ X, ⟪p, g⟫ = X * ⟪g, g⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, ⟪x 2 - x 3, g⟫ = Z * ⟪g, g⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨T, hT⟩ : ∃ T, ⟪e, g⟫ = T * ⟪g, g⟫ := ⟨_, (div_mul_cancel₀ _ G0.ne').symm⟩
  obtain ⟨X0, aX, -, -, s1T, Ts, ang⟩ := ApexEdgeHeights.heights W S.nums hL (X := X) (Z := Z) (S := T) (hp ▸ hg ▸ hX) (hg ▸ hZ) (he ▸ hg ▸ hT)
  rw [← he, ← hp, ← hg] at ang
  have s10 := S.s10
  have T0 : 0 < T := s10.trans_le s1T
  have T1 : T < 1 := Ts.trans_lt S.Vs.s01
  have R1 := S.R1
  have R0 : 0 < R := one_pos.trans R1
  have j0 : 0 < 1 - i := sub_pos.2 (W.iJ.trans J1)
  have eR : (1 - J) * R - k = c * s1 := by
    obtain ⟨t, t0, h⟩ := S.Vs.u0
    have hA : x 0 - x 3 = view x J c k := W.hA
    have z : ⟪U 0, x 0 - x 3⟫ = ⟪U 0, view x 1 0 0⟫ := by
      have h1 := on W.a0 0 5
      rw [inner_sub_right] at h1
      simp only [view, one_smul, zero_smul, add_zero, inner_sub_right]
      linarith
    rw [hA, h, h] at z
    have z' := mul_left_cancel₀ t0.ne' z
    linear_combination -z'
  have mbR : m - b * s1 < (a - 1) * R := by
    obtain ⟨t, t0, h⟩ := S.Vs.u0
    have h1 : ⟪U 0, x 2 - x 3⟫ < ⟪U 0, view x 1 0 0⟫ := by
      have h2 := off W.a0 2 5
      rw [inner_sub_right] at h2
      simp only [view, one_smul, zero_smul, add_zero, inner_sub_right]
      linarith
    have e1 := (W.ev (U 0)).1
    have e2 : ⟪U 0, x 5 - x 3⟫ = t * R := by
      have := h 1 0 0
      simp only [view, one_smul, zero_smul, add_zero] at this
      rw [this]; ring
    have e3 : ⟪U 0, x 4 - x 3⟫ = t * s1 := by
      have := h 0 1 0
      simp only [view, one_smul, zero_smul, add_zero, zero_add] at this
      rw [this]; ring
    have e4 : ⟪U 0, x 6 - x 3⟫ = t := by
      have := h 0 0 1
      simp only [view, one_smul, zero_smul, zero_add] at this
      rw [this]; ring
    rw [h] at h1
    rw [e2, e3, e4] at e1
    have h3 := mul_lt_mul_of_pos_left h1 a0
    have h4 : t * (m - b * s1) < t * ((a - 1) * R) := by linarith
    exact lt_of_mul_lt_mul_left h4 t0.le
  have β0 : 0 < a - 1 := pos_of_mul_pos_left ((sub_pos.2 S.nums.mb).trans mbR) R0.le
  have XR : X < R := by
    have h1 : b * s1 ≤ b * T := mul_le_mul_of_nonneg_left s1T b0.le
    have h2 : (a - 1) * X < (a - 1) * R := lt_of_le_of_lt (aX.trans (by linarith)) mbR
    exact lt_of_mul_lt_mul_left h2 β0.le
  have gg' : ⟪g, o⟫ = -((k + c * T - (1 - J) * X) * ⟪g, g⟫) := by
    rw [g', inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm p g, real_inner_comm e g, hX, hT]
    ring
  have r0 : 0 < k + c * T - (1 - J) * X := by
    have h : k + c * T - (1 - J) * X = (1 - J) * (R - X) + c * (T - s1) := by linear_combination -eR
    rw [h]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 J1) (sub_pos.2 XR)) (mul_nonneg c0.le (sub_nonneg.2 s1T))
  -- independence of `g` from `g'` and from `w`
  have indep : ∀ α β γ : ℝ, (α ≠ 0 ∨ β ≠ 0) → 0 < ⟪α • p + β • e + γ • g, α • p + β • e + γ • g⟫ := fun α β γ h => by
    refine real_inner_self_pos.2 fun z => ?_
    obtain ⟨h1, h2, -⟩ := coeff Δ z
    exact h.elim (· h1) (· h2)
  obtain ⟨q, hq⟩ : ∃ z, z = ⟪g, o⟫ := ⟨_, rfl⟩
  have CS : q ^ 2 < ⟪g, g⟫ * ⟪o, o⟫ := by
    have v : ⟪g, g⟫ • (o) - q • g = (⟪g, g⟫ * (1 - J)) • p + (-(⟪g, g⟫ * c)) • e + (-(⟪g, g⟫ * k) - q) • g := by
      rw [g']; module
    have h := indep (⟪g, g⟫ * (1 - J)) (-(⟪g, g⟫ * c)) (-(⟪g, g⟫ * k) - q) (.inr (neg_ne_zero.2 (mul_pos G0 c0).ne'))
    rw [← v] at h
    have h' : ⟪⟪g, g⟫ • (o) - q • g, ⟪g, g⟫ • (o) - q • g⟫ = ⟪g, g⟫ * (⟪g, g⟫ * ⟪o, o⟫ - q ^ 2) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm g (o), ← hq]; ring
    rw [h'] at h
    exact sub_pos.1 (pos_of_mul_pos_right h G0.le)
  have ww : (X - 1) ^ 2 * ⟪g, g⟫ < ⟪p - g, p - g⟫ := by
    have v : (1 : ℝ) • p + (0 : ℝ) • e + (-X) • g = p - X • g := by module
    have h := indep 1 0 (-X) (.inl one_ne_zero)
    rw [v] at h
    have h' : ⟪p - X • g, p - X • g⟫ = ⟪p - g, p - g⟫ - (X - 1) ^ 2 * ⟪g, g⟫ := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm p g, hX]; ring
    rw [h'] at h
    exact sub_pos.1 h
  -- the angle
  have key : 0 < ⟪p - g, o⟫ + (k + c * T - (1 - J) * X) * ⟪p - g, g⟫ := by
    have ce : c • e = (1 - J) • (p - g) + (1 - J - k) • g - (o) := by rw [g']; module
    have h1 : c * ⟪e, p - X • g⟫ ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos c0.le ?_
      rw [inner_sub_right, real_inner_smul_right, hT]
      rw [hX] at ang
      linarith
    rw [← real_inner_smul_left, ce] at h1
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right] at h1
    have gp : ⟪g, p⟫ = X * ⟪g, g⟫ := by rw [real_inner_comm, hX]
    have h2 : 0 < (1 - J) * (⟪p - g, p - g⟫ - (X - 1) ^ 2 * ⟪g, g⟫) := mul_pos (sub_pos.2 J1) (sub_pos.2 ww)
    have h3 : ⟪p - g, p - g⟫ = ⟪p, p⟫ - 2 * (X * ⟪g, g⟫) + ⟪g, g⟫ := by
      simp only [inner_sub_left, inner_sub_right]
      rw [gp, hX]; ring
    have og : ⟪o, g⟫ = -((k + c * T - (1 - J) * X) * ⟪g, g⟫) := by rw [real_inner_comm, gg']
    rw [inner_sub_left, inner_sub_left, hX, gg', real_inner_comm o p]
    rw [hX, gp, og] at h1
    rw [h3] at h2
    linear_combination h1 + h2
  rw [w, ← hq]
  have qe : q = -((k + c * T - (1 - J) * X) * ⟪g, g⟫) := hq.trans gg'
  have eg : ⟪e, g⟫ < ⟪g, g⟫ := by
    rw [hT]; linarith [mul_lt_mul_of_pos_right T1 G0]
  refine ⟨by rw [qe, neg_neg]; exact mul_pos r0 G0, CS, ?_, he ▸ eg, fun U0 => ?_⟩
  · have := mul_pos key G0
    rw [qe]; linear_combination this
  · have X1 : X < 1 := by
      rw [inner_sub_left, hX] at U0
      exact lt_of_mul_lt_mul_right (a := ⟪g, g⟫) (by linarith) G0.le
    have h1 : ⟪p, g⟫ < ⟪g, g⟫ := by
      rw [hX]; linarith [mul_lt_mul_of_pos_right X1 G0]
    refine ⟨?_, real_inner_comm p g ▸ h1⟩
    rw [hT]
    refine lt_of_le_of_lt ang ?_
    exact mul_lt_mul_of_pos_left h1 T0

/-- **The coupling.** Two angle inequalities with the same coupling coefficient `r` give the signs of `U` and `V`. -/
theorem couple {W W' r U V : ℝ} (W0 : 0 < W) (W0' : 0 < W') (r0 : 0 < r) (cs : r ^ 2 < W * W') (h1 : 0 < V * W + r * U) (h2 : 0 < -U * W' + r * -V) : U < 0 ∧ 0 < V := by
  constructor
  · have h : 0 < -U * (W * W' - r ^ 2) := by
      have := add_pos (mul_pos r0 h1) (mul_pos W0 h2)
      linear_combination this
    exact neg_pos.1 (pos_of_mul_pos_left h (sub_pos.2 cs).le)
  · have h : 0 < V * (W * W' - r ^ 2) := by
      have := add_pos (mul_pos W0' h1) (mul_pos r0 h2)
      linear_combination this
    exact pos_of_mul_pos_left h (sub_pos.2 cs).le

/-- **The first row**, at the view from `5` to `1`. -/
theorem ring_row (W : Ring x U V a b m i d f J c k) (La : 0 < (1 - J) * f - (1 - i) * k) (km : J * m < k) (Jc : 1 ≤ J + c) (bJ : 1 ≤ b * J + c) (fd : (1 - i) * (1 - c - k) < J * (f - d))
    (hL : ¬ IsLocallyRupert (univ.image x)) : 0 ≤ ⟪x 1 - x 5, x 3 - x 2⟫ := by
  have U0z : ⟪U 0, x 1 - x 5⟫ = 0 := on W.a0 1 5
  have U1z : ⟪U 1, x 1 - x 5⟫ = 0 := on W.a1 1 5
  have U2n : ⟪U 2, x 1 - x 5⟫ < 0 := off W.a2 1 5
  have U3n : ⟪U 3, x 1 - x 5⟫ < 0 := off W.a3 1 5
  have U4n : ⟪U 4, x 1 - x 5⟫ < 0 := off W.a4 1 5
  refine (StoppedWall.ring_rows W La km Jc bJ fd hL (fun n => ?_) fun n => (StoppedWall.apices_v W fd n).le).1
  fin_cases n
  exacts [U0z.le, U1z.le, U2n.le, U3n.le, U4n.le]

/-- **The second row**: `5` is above `1` in the view `e - u p`, by the quadrilateral `1 5 3 6`. -/
theorem second_row (S : Side x U V a b m i d f J c k s1 R H s0 G N) (hL : ¬ IsLocallyRupert (univ.image x)) (b1 : b < 1) (h0 : 0 < J + c + k - 1) (M0 : m < a - 1 + b)
    (v0 : (N + m - a) / b < 0) : 0 ≤ ⟪view x (-((m * G + 1 - a) / b)) 1 0, x 5 - x 1⟫ := by
  have W := S.W
  have Vs := S.Vs
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have d0 := W.d0
  have J1 := W.J1
  have i1 : i < 1 := W.iJ.trans J1
  have J0 : 0 < J := i0.trans W.iJ
  have δ0 := S.δ0
  have Ru := S.Ru
  have u0 := S.u0
  have C3 := S.C3
  have s10 := S.s10
  have R1 := S.R1
  have R0 : 0 < R := one_pos.trans R1
  have ss := Vs.ss
  have s01 := Vs.s01
  obtain ⟨v, hv⟩ : ∃ z, z = (N + m - a) / b := ⟨_, rfl⟩
  rw [← hv] at v0 C3
  obtain ⟨u, hu⟩ : ∃ z, z = (m * G + 1 - a) / b := ⟨_, rfl⟩
  rw [← hu] at Ru u0 ⊢
  have us : u < s1 := lt_of_le_of_lt (le_mul_of_one_le_left u0 R1.le) Ru
  have u1 : u < 1 := us.trans (ss.trans s01)
  have bu : b * u < 1 := lt_of_le_of_lt (mul_le_of_le_one_left u0 b1.le) u1
  have H1 : H < 1 := by
    obtain ⟨p, p0, h⟩ := Vs.v0
    have h1 : ⟪V 0, view x 1 0 0⟫ < ⟪V 0, view x 0 0 1⟫ := by
      have h2 := off W.b0 5 6
      rw [inner_sub_right] at h2
      simp only [view, one_smul, zero_smul, zero_add, add_zero, inner_sub_right] at h2 ⊢
      linarith
    rw [h, h] at h1
    have := lt_of_mul_lt_mul_left h1 p0.le
    linarith
  have Hu : H * u < s0 := lt_of_le_of_lt (mul_le_of_le_one_left u0 H1.le) (us.trans ss)
  have Iu : (1 - c - k) / J * u < 1 := by
    have : (1 - c - k) / J ≤ 1 := by rw [div_le_one J0]; linarith
    exact lt_of_le_of_lt (mul_le_of_le_one_left u0 this) u1
  have Nv : 0 < N * u - v := by
    have e : N * u - v = (a - m) * u + (b * u - 1) * v := by rw [C3]; ring
    rw [e]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) u0) (mul_pos_of_neg_of_neg (sub_neg.2 bu) v0)
  have dub : d * u < i := by
    have h1 : d * u ≤ i * b * u := mul_le_mul_of_nonneg_right di.le u0
    have h2 := mul_lt_mul_of_pos_left bu i0
    linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ³, ∀ δ, w δ = view x (-(u + δ)) 1 (-δ) := ⟨_, fun _ => rfl⟩
  have lim : Tendsto w (𝓝[>] 0) (𝓝 (view x (-u) 1 0)) := by
    have c : Continuous fun δ : ℝ => view x (-(u + δ)) 1 (-δ) := by unfold view; fun_prop
    have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [add_zero, neg_zero] at h
    exact h.congr fun δ => (hw δ).symm
  have cl : IsClosed {v : ℝ³ | 0 ≤ ⟪v, x 5 - x 1⟫} := isClosed_le continuous_const (by fun_prop)
  refine cl.mem_of_tendsto lim ?_
  have ev : ∀ g : ℝ → ℝ, Continuous g → 0 < g 0 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < g δ := fun g c h =>
    ((c.tendsto 0).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    ev (fun δ => s1 - R * u - δ * (R + 1)) (by fun_prop) (by simpa using Ru),
    ev (fun δ => 1 / b - u - δ) (by fun_prop) (by
      have : u < 1 / b := by rw [lt_div_iff₀ b0]; linarith
      simpa using this),
    ev (fun δ => 1 - u - δ * (1 + (1 - J - c) / k)) (by fun_prop) (by simpa using u1),
    ev (fun δ => s0 - H * u - δ * (H + 1)) (by fun_prop) (by simpa using Hu),
    ev (fun δ => N * u - v + δ * (N + 1)) (by fun_prop) (by simpa using Nv),
    ev (fun δ => 1 - (1 - c - k) / J * u - δ * ((1 - c - k) / J + 1)) (by fun_prop) (by simpa using Iu),
    ev (fun δ => i - d * u - d * δ) (by fun_prop) (by simpa using dub),
    ev (fun δ => f - d * δ) (by fun_prop) (by
      have : 0 < f := by linarith
      simpa using this),
    ev (fun δ => i + f - d - 1 - 2 * d * δ) (by fun_prop) (by
      have : 0 < i + f - d - 1 := by linarith
      simpa using this)] with δ (δ0' : 0 < δ) e0 e2 e4 e5 e6 e9 eA eF eW
  have U0p : 0 < ⟪U 0, w δ⟫ := by
    obtain ⟨p, p0, h⟩ := Vs.u0
    rw [hw, h]; exact mul_pos p0 (by linarith)
  have U1n : ⟪U 1, w δ⟫ < 0 := by
    obtain ⟨p, p0, h⟩ := Vs.u1
    rw [hw, h, ← hu]
    refine mul_neg_of_pos_of_neg p0 ?_
    linarith [mul_pos Vs.G0 δ0']
  have U2n : ⟪U 2, w δ⟫ < 0 := by
    obtain ⟨p, p0, h⟩ := Vs.u2
    rw [hw, h]
    refine mul_neg_of_pos_of_neg p0 ?_
    have h5 : δ < m / b := by
      have h2 : δ < s1 := by
        have h3 : 0 ≤ R * u := mul_nonneg R0.le u0
        have h4 : δ ≤ δ * (R + 1) := le_mul_of_one_le_right δ0'.le (by linarith)
        linarith
      rw [lt_div_iff₀ b0]
      have := mul_lt_mul_of_pos_left h2 b0
      have := S.nums.mb
      linarith
    linarith
  have U3p : 0 < ⟪U 3, w δ⟫ := by
    obtain ⟨p, p0, h⟩ := Vs.u3
    rw [hw, h]; exact mul_pos p0 (by linarith)
  have U4p : 0 < ⟪U 4, w δ⟫ := by
    obtain ⟨p, p0, h⟩ := Vs.u4
    rw [hw, h]; exact mul_pos p0 (by linarith)
  have V0p : 0 < ⟪V 0, w δ⟫ := by
    obtain ⟨p, p0, h⟩ := Vs.v0
    rw [hw, h]; exact mul_pos p0 (by linarith)
  have V1n : ⟪V 1, w δ⟫ < 0 := by
    obtain ⟨p, p0, h⟩ := Vs.v1
    rw [hw, h, ← hv]
    refine mul_neg_of_pos_of_neg p0 ?_
    linarith
  have V2n : ⟪V 2, w δ⟫ < 0 := by
    obtain ⟨p, p0, h⟩ := Vs.v2
    rw [hw, h]
    refine mul_neg_of_pos_of_neg p0 ?_
    have : 1 / b = b⁻¹ := one_div b
    linarith
  have V3p : 0 < ⟪V 3, w δ⟫ := by
    obtain ⟨p, p0, h⟩ := Vs.v3
    rw [hw, h]; exact mul_pos p0 (by linarith)
  have V4p : 0 < ⟪V 4, w δ⟫ := by
    obtain ⟨p, p0, h⟩ := Vs.v4
    rw [hw, h]; exact mul_pos p0 (by linarith)
  have w0 : w δ ≠ 0 := fun e => by
    rw [e, inner_zero_right] at V3p; exact lt_irrefl _ V3p
  have ho : HasOutline x (w δ) ![1, 5, 3, 6] := by
    refine outline_of W w0 _ ![0, 3, 8, 5] ![1, 2, 7, 6] (fun j => ?_) (fun j => ?_) (by unfold StoppedWall.ringFaces; decide)
    · fin_cases j
      exacts [U0p, U3p, V3p, V0p]
    · fin_cases j
      exacts [U1n, U2n, V2n, V1n]
  obtain ⟨σ, hB⟩ : ∃ s, Bip x s 5 6 U V := bip_of W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4
  have Q := MinimalityExtra.quadrilateralOutlineAlternates x (w δ) ![1, 5, 3, 6] hB.hx (by decide) ho hL
  change max ⟪x 5, w δ⟫ ⟪x 6, w δ⟫ ≤ min ⟪x 1, w δ⟫ ⟪x 3, w δ⟫ ∨ max ⟪x 1, w δ⟫ ⟪x 3, w δ⟫ ≤ min ⟪x 5, w δ⟫ ⟪x 6, w δ⟫ at Q
  -- the crossing of `56` and `13`
  obtain ⟨W0, hW0⟩ : ∃ z, z = i + f - d * (u + δ + δ) := ⟨_, rfl⟩
  have W1 : 0 < W0 := by
    have : d * u ≤ d := mul_le_of_le_one_right d0.le u1.le
    linarith
  obtain ⟨μ, hμ⟩ : ∃ z, z = 1 / W0 := ⟨_, rfl⟩
  have μ0 : 0 < μ := hμ ▸ one_div_pos.2 W1
  have μW : μ * W0 = 1 := by rw [hμ, one_div_mul_cancel W1.ne']
  obtain ⟨l, hl⟩ : ∃ z, z = μ * (i - d * (u + δ)) := ⟨_, rfl⟩
  have l0 : 0 ≤ l := hl ▸ mul_nonneg μ0.le (by linarith)
  have l1 : l ≤ 1 := by
    have e : 1 - l = μ * (f - d * δ) := by rw [hl]; rw [hW0] at μW; linear_combination -μW
    have := mul_nonneg μ0.le eF.le
    linarith
  have μ1 : μ ≤ 1 := by
    have : 1 ≤ W0 := by
      have : d * u ≤ d := mul_le_of_le_one_right d0.le u1.le
      linarith
    have := mul_le_mul_of_nonneg_left this μ0.le
    linarith
  have cross : l • x 5 + (1 - l) • x 6 - (μ • x 1 + (1 - μ) • x 3) = (μ * d) • w δ := by
    have e1 : x 1 = x 3 + (x 1 - x 3) := by abel
    have e5 : x 5 = x 3 + (x 5 - x 3) := by abel
    have e6 : x 6 = x 3 + (x 6 - x 3) := by abel
    rw [hw, view]
    conv_lhs => rw [e1, e5, e6, W.hB]
    generalize x 5 - x 3 = p
    generalize x 4 - x 3 = e
    generalize x 6 - x 3 = g
    rw [hW0] at μW
    match_scalars <;> (try rw [hl]) <;> first | linear_combination -μW | ring
  have h := congrArg (fun v => ⟪v, w δ⟫) cross
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at h
  have ww : 0 < μ * d * ⟪w δ, w δ⟫ := mul_pos (mul_pos μ0 d0) (real_inner_self_pos.2 w0)
  rcases Q with Q | Q
  · exfalso
    obtain ⟨q1, q2⟩ := max_le_iff.1 Q
    obtain ⟨q11, q13⟩ := le_min_iff.1 q1
    obtain ⟨q21, q23⟩ := le_min_iff.1 q2
    have k1 := mul_le_mul_of_nonneg_left (le_min q11 q13) l0
    have k2 := mul_le_mul_of_nonneg_left (le_min q21 q23) (sub_nonneg.2 l1)
    have k3 := mul_le_mul_of_nonneg_left (min_le_left ⟪x 1, w δ⟫ ⟪x 3, w δ⟫) μ0.le
    have k4 := mul_le_mul_of_nonneg_left (min_le_right ⟪x 1, w δ⟫ ⟪x 3, w δ⟫) (sub_nonneg.2 μ1)
    linarith
  · have := (le_min_iff.1 (le_trans (le_max_left _ _) Q)).1
    rw [inner_sub_right, real_inner_comm (x 5), real_inner_comm (x 1)]
    exact sub_nonneg.2 this

/-- **The three rows contradict each other** if `e·p < e·g`, `g·p < g·g` and `κ` holds. -/
theorem finish (S : Side x U V a b m i d f J c k s1 R H s0 G N) (hL : ¬ IsLocallyRupert (univ.image x)) (b1 : b < 1) (h0 : 0 < J + c + k - 1) (Jc : 1 < J + c)
    (bJ : 1 < b * J + c) (M0 : m < a - 1 + b) (km : J * m < k) (v0 : (N + m - a) / b < 0) (κ : (a + b - 1) * (1 - f) ≤ m * (i - d))
    (ep : ⟪x 4 - x 3, x 5 - x 3⟫ < ⟪x 4 - x 3, x 6 - x 3⟫) (gp : ⟪x 6 - x 3, x 5 - x 3⟫ < ⟪x 6 - x 3, x 6 - x 3⟫)
    (eg : ⟪x 4 - x 3, x 6 - x 3⟫ < ⟪x 6 - x 3, x 6 - x 3⟫) : False := by
  have W := S.W
  have Vs := S.Vs
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have d0 := W.d0
  have c0 := W.c0
  have J1 := W.J1
  have i1 : i < 1 := W.iJ.trans J1
  have J0 : 0 < J := i0.trans W.iJ
  have δ0 := S.δ0
  have La : 0 < (1 - J) * f - (1 - i) * k := S.es ▸ mul_pos S.s10 (add_pos (mul_pos c0 (sub_pos.2 i1)) (mul_pos d0 (sub_pos.2 J1)))
  have fd : (1 - i) * (1 - c - k) < J * (f - d) := by
    have h1 : (1 - i) * (1 - c - k) ≤ (1 - i) * J := mul_le_mul_of_nonneg_left (by linarith) (sub_pos.2 i1).le
    have h2 : J * (1 - i) < J * (f - d) := mul_lt_mul_of_pos_left (by linarith) J0
    linarith
  have row9 := ring_row W La km Jc.le bJ.le fd hL
  have row10 := second_row S hL b1 h0 M0 v0
  have row12 := OneLabel.upper_row W Vs hL b0 Vs.G0 S.s10 (S.s10.trans Vs.ss) δ0 M0 κ S.u0 v0.le (.inl v0)
  obtain ⟨u, hu⟩ : ∃ z, z = (m * G + 1 - a) / b := ⟨_, rfl⟩
  have u0 : 0 ≤ u := hu ▸ S.u0
  have bu : b * u < 1 := by
    have h1 : u < s1 := lt_of_le_of_lt (le_mul_of_one_le_left u0 S.R1.le) (hu ▸ S.Ru)
    exact lt_of_le_of_lt (mul_le_of_le_one_left u0 b1.le) (h1.trans (Vs.ss.trans Vs.s01))
  obtain ⟨p, hp⟩ : ∃ z, z = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ z, z = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ z, z = x 6 - x 3 := ⟨_, rfl⟩
  have eB : x 1 - x 3 = i • p - d • e + f • g := by rw [hp, he, hg]; exact W.hB
  have M1 : x 5 - x 1 = p - (x 1 - x 3) := by rw [hp]; abel
  have C : a • (x 3 - x 2) = -(p - b • e + m • g) := by
    rw [← neg_sub (x 2), smul_neg, hp, he, hg]
    conv_rhs => rw [W.hm]
    module
  obtain ⟨M, hM⟩ : ∃ z, z = x 5 - x 1 := ⟨_, rfl⟩
  have r9 : 0 ≤ ⟪M, p⟫ - b * ⟪M, e⟫ + m * ⟪M, g⟫ := by
    have h : a * ⟪x 1 - x 5, x 3 - x 2⟫ = ⟪M, p⟫ - b * ⟪M, e⟫ + m * ⟪M, g⟫ := by
      rw [← real_inner_smul_right, C, ← neg_sub (x 5), ← hM, inner_neg_neg, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    exact h ▸ mul_nonneg a0.le row9
  have r10 : 0 ≤ ⟪M, e⟫ - u * ⟪M, p⟫ := by
    rw [← hu, ← hM, view, ← hp, ← he] at row10
    simp only [inner_add_left, real_inner_smul_left, zero_smul, add_zero, one_smul] at row10
    rw [real_inner_comm M p, real_inner_comm M e] at row10
    linear_combination row10
  have r12 : ⟪e, g⟫ ≤ ⟪e, x 1 - x 3⟫ := by
    have h : x 1 - x 6 = (x 1 - x 3) - g := by rw [hg]; abel
    rw [view, h, ← he] at row12
    simp only [zero_smul, zero_add, add_zero, one_smul, inner_sub_right] at row12 ⊢
    linarith
  have eM : ⟪M, e⟫ < 0 := by
    have h : ⟪M, e⟫ = ⟪e, p⟫ - ⟪e, x 1 - x 3⟫ := by rw [real_inner_comm, hM, M1, inner_sub_right]
    rw [← hp, ← he, ← hg] at ep
    linarith
  have gM : ⟪M, g⟫ ≤ 0 := by
    rw [real_inner_comm, hM, M1, inner_sub_right, eB, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    have G0 : 0 ≤ ⟪g, g⟫ := real_inner_self_nonneg
    rw [← hp, ← hg] at gp
    rw [← he, ← hg, real_inner_comm] at eg
    have h1 := mul_le_mul_of_nonneg_left gp.le (sub_pos.2 i1).le
    have h2 := mul_le_mul_of_nonneg_left eg.le d0.le
    have h3 := mul_le_mul_of_nonneg_right (show 1 - i + d ≤ f by linarith) G0
    linarith
  have sum : 0 ≤ (1 - b * u) * ⟪M, e⟫ + u * m * ⟪M, g⟫ := by
    have := add_nonneg (mul_nonneg u0 r9) r10
    linear_combination this
  have h1 := mul_neg_of_pos_of_neg (sub_pos.2 bu) eM
  have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg u0 m0.le) gM
  linarith

theorem contra (W : Ring x U V a b m i d f J c k) (W' : Ring y ![V 2, V 1, V 0, V 4, V 3] ![U 2, U 1, U 0, U 4, U 3] a' b' m' i' d' f' J' c' k') (hy : y = x ∘ ![3, 2, 1, 0, 4, 6, 5])
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 < s1) (n0 : b * s1 < m)
    (hu : (a - 1) * f ≤ (1 - i) * m) (hv : i * (m - a + 1) ≤ f - 1 + i) (δ0 : d + 1 < i + f)
    (es' : s1' * (c' * (1 - i') + d' * (1 - J')) = (1 - J') * f' - (1 - i') * k') (s10' : 0 < s1') (n0' : b' * s1' < m')
    (hu' : (a' - 1) * f' ≤ (1 - i') * m') (hv' : i' * (m' - a' + 1) ≤ f' - 1 + i') (δ0' : d' + 1 < i' + f')
    (hL : ¬ IsLocallyRupert (univ.image x)) : False := by
  obtain ⟨R, H, s0, G, N, S⟩ := one W es s10 n0 hu hv δ0
  obtain ⟨R', H', s0', G', N', S'⟩ := one W' es' s10' n0' hu' hv' δ0'
  have hyx : x = y ∘ ![3, 2, 1, 0, 4, 6, 5] := by
    rw [hy]; funext j; fin_cases j <;> rfl
  have UU : U = ![![U 2, U 1, U 0, U 4, U 3] 2, ![U 2, U 1, U 0, U 4, U 3] 1, ![U 2, U 1, U 0, U 4, U 3] 0, ![U 2, U 1, U 0, U 4, U 3] 4, ![U 2, U 1, U 0, U 4, U 3] 3] := by
    funext j; fin_cases j <;> rfl
  have VV : V = ![![V 2, V 1, V 0, V 4, V 3] 2, ![V 2, V 1, V 0, V 4, V 3] 1, ![V 2, V 1, V 0, V 4, V 3] 0, ![V 2, V 1, V 0, V 4, V 3] 4, ![V 2, V 1, V 0, V 4, V 3] 3] := by
    funext j; fin_cases j <;> rfl
  have hL' : ¬ IsLocallyRupert (univ.image y) := by
    have e : univ.image y = univ.image x := by
      apply Subset.antisymm
      · intro z hz
        obtain ⟨j, -, rfl⟩ := mem_image.1 hz
        rw [hy]; exact mem_image_of_mem _ (mem_univ _)
      · intro z hz
        obtain ⟨j, -, rfl⟩ := mem_image.1 hz
        rw [hyx]; exact mem_image_of_mem _ (mem_univ _)
    rwa [e]
  obtain ⟨⟨J'e, k'e, c'e, h0⟩, ⟨q1, q3⟩, Jc, b1, bJ, M, M0, km, v0⟩ := change S S' hy
  have S2 : Side x ![![U 2, U 1, U 0, U 4, U 3] 2, ![U 2, U 1, U 0, U 4, U 3] 1, ![U 2, U 1, U 0, U 4, U 3] 0, ![U 2, U 1, U 0, U 4, U 3] 4, ![U 2, U 1, U 0, U 4, U 3] 3]
      ![![V 2, V 1, V 0, V 4, V 3] 2, ![V 2, V 1, V 0, V 4, V 3] 1, ![V 2, V 1, V 0, V 4, V 3] 0, ![V 2, V 1, V 0, V 4, V 3] 4, ![V 2, V 1, V 0, V 4, V 3] 3] a b m i d f J c k s1 R H s0 G N := by
    rw [← UU, ← VV]; exact S
  obtain ⟨⟨-, -, -, h0'⟩, ⟨r1, r3⟩, Jc', b1', bJ', M', M0', km', v0'⟩ := change S' S2 hyx
  -- the coupling of the two angles
  obtain ⟨g0, cs, A1, E1⟩ := angle S hL
  obtain ⟨-, -, A2, E2⟩ := angle S' hL'
  have y0 : y 0 = x 3 := by rw [hy]; rfl
  have y3 : y 3 = x 0 := by rw [hy]; rfl
  have y5 : y 5 = x 6 := by rw [hy]; rfl
  have y6 : y 6 = x 5 := by rw [hy]; rfl
  have g2 : y 6 - y 3 = x 5 - x 0 := by rw [y6, y3]
  have gg : y 5 - y 0 = x 6 - x 3 := by rw [y5, y0]
  have w2 : y 5 - y 6 = -(x 5 - x 6) := by rw [y5, y6, neg_sub]
  have pos : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ ∧ 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    have h := lt_of_le_of_lt (sq_nonneg _) cs
    have h1 := pos_of_mul_pos_left h real_inner_self_nonneg
    exact ⟨h1, pos_of_mul_pos_right h h1.le⟩
  rw [w2, gg, g2, inner_neg_left, inner_neg_left, real_inner_comm (x 6 - x 3) (x 5 - x 0)] at A2
  obtain ⟨Un, Vp⟩ := couple pos.1 pos.2 g0 (by rw [neg_sq]; exact cs) A1 A2
  have d0 := W.d0
  have h0'' := h0
  have δ0a : 0 < i + f - d - 1 := by linarith
  have δ0b : 0 < i' + f' - d' - 1 := by linarith
  have hh : (J' + c' + k' - 1) * (J + c + k - 1) = 1 := by linear_combination J'e + k'e + c'e
  rcases le_total ((J + c + k - 1) * (i' + f' - d' - 1) * i) ((i + f - d - 1) * i') with h | h
  · obtain ⟨E1a, E1b⟩ := E1
    obtain ⟨ep, gp⟩ := E1b Un
    exact finish S hL b1 h0 Jc bJ M0 km v0 (pick W.pos.1 d0 Jc h0 δ0a δ0b M q3 h) ep gp E1a
  · obtain ⟨E2a, E2b⟩ := E2
    have Vn : ⟪y 5 - y 6, y 6 - y 3⟫ < 0 := by
      rw [w2, g2, inner_neg_left]; exact neg_neg_of_pos Vp
    obtain ⟨ep, gp⟩ := E2b Vn
    have h' : (J' + c' + k' - 1) * (i + f - d - 1) * i' ≤ (i' + f' - d' - 1) * i := by
      have := mul_le_mul_of_nonneg_left h h0'.le
      linear_combination this + (i' + f' - d' - 1) * i * hh
    exact finish S' hL' b1' h0' Jc' bJ' M0' km' v0' (pick W'.pos.1 W'.d0 Jc' h0' δ0b δ0a M' r3 h') ep gp E2a

theorem reindex {t u : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x t n) (σ : Fin 7 → Fin 7) (hs : ∀ j, σ j ∈ t ↔ j ∈ u) : IsOuterNormal (x ∘ σ) u n :=
  fun i hi j => ⟨fun hj => (h (σ i) ((hs i).2 hi) (σ j)).1 ((hs j).2 hj), fun hj => (h (σ i) ((hs i).2 hi) (σ j)).2 (mt (hs j).1 hj)⟩

end TwoMirrorLabels

open TwoMirrorLabels in
theorem bipyramidWithTwoMirrorLabelsLocally : BipyramidWithTwoMirrorLabelsLocally := by
  rintro x U V a b m i d f J c k s1 a' b' m' i' d' f' J' c' k' s1' a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
    ⟨hm, hA, hB, c0, d0, iJ, J1, es, s10, n0, hu, hv, δ0⟩ ⟨hm', hA', hB', c0', d0', iJ', J1', es', s10', n0', hu', hv', δ0'⟩ A
  have W : StoppedWall.Ring x U V a b m i d f J c k := ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, hm, hA, hB, c0, d0, iJ, J1⟩
  have W' : StoppedWall.Ring (x ∘ ![3, 2, 1, 0, 4, 6, 5]) ![V 2, V 1, V 0, V 4, V 3] ![U 2, U 1, U 0, U 4, U 3] a' b' m' i' d' f' J' c' k' :=
    ⟨reindex b2 _ (by decide), reindex b1 _ (by decide), reindex b0 _ (by decide), reindex b4 _ (by decide), reindex b3 _ (by decide),
      reindex a2 _ (by decide), reindex a1 _ (by decide), reindex a0 _ (by decide), reindex a4 _ (by decide), reindex a3 _ (by decide), hm', hA', hB', c0', d0', iJ', J1'⟩
  by_contra hL
  have M := W'.map A
  have e1 : ∀ L : ℝ³ → ℝ³, (fun i => L (![V 2, V 1, V 0, V 4, V 3] i)) = ![L (V 2), L (V 1), L (V 0), L (V 4), L (V 3)] := fun L => by
    funext i; fin_cases i <;> rfl
  have e2 : ∀ L : ℝ³ → ℝ³, (fun i => L (![U 2, U 1, U 0, U 4, U 3] i)) = ![L (U 2), L (U 1), L (U 0), L (U 4), L (U 3)] := fun L => by
    funext i; fin_cases i <;> rfl
  rw [e1, e2] at M
  exact contra (W.map A) M rfl es s10 n0 hu hv δ0 es' s10' n0' hu' hv' δ0' hL

namespace TwoMirrorLabels

/-! ### An example -/

/-- A solid with a label in both numberings. -/
noncomputable def exX : Fin 7 → ℝ³ :=
  ![!₂[-6, 8, -4], !₂[-6, -5, -1], !₂[6, -3, -5], !₂[5, -2, 8], !₂[1, 7, 6], !₂[6, 1, -6], !₂[-6, -5, 1]]

noncomputable def exU : Fin 5 → ℝ³ := ![!₂[-47, -36, -156], !₂[-7, -6, -24], !₂[53, 1, 4], !₂[120, 58, 21], !₂[72, 134, -37]]

noncomputable def exV : Fin 5 → ℝ³ := ![!₂[-1, 0, 0], !₂[1, -6, 0], !₂[16, -75, 7], !₂[-23, -2, 37], !₂[-125, 35, 91]]

theorem outer_of_values {t : Finset (Fin 7)} {n : ℝ³} {v : ℝ} (h : ∀ j, (j ∈ t → ⟪n, exX j⟫ = v) ∧ (j ∉ t → ⟪n, exX j⟫ < v)) : IsOuterNormal exX t n :=
  fun i hi j => by
    rw [(h i).1 hi]; exact h j

/-- The solid `exX` satisfies all hypotheses of `BipyramidWithTwoMirrorLabelsLocally`. So all its linear images are locally Rupert. -/
theorem ex_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (exX j)) := by
  refine MinimalityExtra.bipyramidWithTwoMirrorLabelsLocally exX exU exV
    (547/502) (307/753) (211/1506) (74/547) (20/547) (561/547) (211/547) (1943/1641) (992/1641) (176/1717)
    (1927/1853) (312/1853) (182/1853) (573/1927) (84/1927) (1976/1927) (992/1927) (1943/1927) (633/1927) (257/703)
    ?u0 ?u1 ?u2 ?u3 ?u4 ?v0 ?v1 ?v2 ?v3 ?v4 ?one ?two A
  case u0 =>
    refine outer_of_values (v := 618) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  case u1 =>
    refine outer_of_values (v := 96) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  case u2 =>
    refine outer_of_values (v := 295) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  case u3 =>
    refine outer_of_values (v := 652) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  case u4 =>
    refine outer_of_values (v := 788) fun j => ?_
    fin_cases j <;> norm_num [exX, exU, PiLp.inner_apply, Fin.sum_univ_three]
  case v0 =>
    refine outer_of_values (v := 6) fun j => ?_
    fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v1 =>
    refine outer_of_values (v := 24) fun j => ?_
    fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v2 =>
    refine outer_of_values (v := 286) fun j => ?_
    fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v3 =>
    refine outer_of_values (v := 185) fun j => ?_
    fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case v4 =>
    refine outer_of_values (v := 666) fun j => ?_
    fin_cases j <;> norm_num [exX, exV, PiLp.inner_apply, Fin.sum_univ_three]
  case one =>
    refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    all_goals ext l; fin_cases l <;> norm_num [exX]
  case two =>
    refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    all_goals
      ext l
      fin_cases l <;> norm_num [exX, Function.comp, Matrix.cons_val]

end TwoMirrorLabels

end MinimalityExtra
