module

public import MinimalityExtra.PentagonalBipyramid.PositiveSecondHeightCases
public import MinimalityExtra.TwoOutlinesAtAnEdge
public import MinimalityExtra.PentagonalBipyramid.Statements4

/-!
# The letter of the face `126` positive: everything but one condition on numbers

A bipyramid over a pentagon with `H > 0`, `I ≤ 0`, `N > 0` is locally Rupert if `Side` holds (`isLocallyRupert_of_side`).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

noncomputable section

namespace MinimalityExtra.PositiveSecondHeight

open StoppedWall SweepThroughAFace PentagonalBipyramid

variable {x : Fin 7 → ℝ³} {a b m i d f J c k H s0 s1 R th : ℝ}

/-- The condition that is left, at the number `th`. With `T = b - m F`, `F = (1-J-c)/k`, `L = J b (T-1) + c T`, `s = (th L - b) / de`,
`Pi = th T J - (a-1) + s s1` and `N1 = (a - m) Pi - G`: `0 ≤ s`, `-(k Pi) ≤ J N1` (that is, `mu ≥ -k/J`) and `0 ≤ G` (that is, `mu ≤ M`). -/
def Side (a b m J c k H s0 s1 R th : ℝ) : Prop :=
  let Tt := b - m * ((1 - J - c) / k)
  let s := (th * (J * b * (Tt - 1) + c * Tt) - b) / (R - b * s1)
  let Pi := th * Tt * J - (a - 1) + s * s1
  let N1 := m * (a - 2) + th * ((1 - k) * Tt - m * J) + ((m - (1 - k) * th) + (b - c * th) * ((H + m - b * s0) - (b * s0 - H)) / b)
  b ≤ th * (J * b * (Tt - 1) + c * Tt) ∧ -(k * Pi) ≤ J * N1 ∧ N1 ≤ (a - m) * Pi

/-- The hypotheses on the numbers. -/
structure Hyps (a b m i d f J c k H s0 : ℝ) : Prop where
  H0 : 0 < H
  ck : 1 ≤ c + k
  am : m ≤ a
  front : (1 - b) * k + m * (1 - J - c) < 0
  far : 1 - c - k + J * (m - b) < 0
  S0 : b * s0 ≤ H + m
  del : b * (J + c + k - 1) < c * (a - 1 + b - m)
  K : b * (1 - i) - d * (a - 1) ≤ 0
  km : k < J * m
  tee : J * (f - d) ≤ (1 - i) * (1 - c - k)
  g : 1 < (b * J + c) * s0
  Np : 0 < b * (1 - f) - d * (a - m)

/-- The solid as a `Case`. -/
private theorem case_of {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums} (W : N.Ring y U V) (L : N.Label) (P : Hyps N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0)
    (hL : ¬ IsLocallyRupert (univ.image y)) :
    ∃ R G M : ℝ, (1 - N.i) * R = N.f - N.d * N.s1 ∧ Case y U V N.a N.b N.m N.i N.d N.f N.J N.c N.k R N.H N.s0 N.s1 G M := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have H1 : N.H < 1 := L.H1
  obtain ⟨G, hG⟩ : ∃ G, G * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 L.L0).ne'⟩
  obtain ⟨M, hN⟩ : ∃ M, M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 L.di).ne'⟩
  obtain ⟨R, H, s0, R1, hR, A2, B2, Vs⟩ := RingEdgeViews.values W L.es hG hN
  have det : 0 < N.J * N.d + N.c * N.i := add_pos (mul_pos J0 L.d0) (mul_pos L.c0 L.i0)
  have e1 : N.J * N.H + N.c * N.s0 + N.k = 1 := L.e1
  have e2 : N.i * N.H - N.d * N.s0 + N.f = 1 := L.e2
  have eH : H = N.H := by
    have h : (H - N.H) * (N.J * N.d + N.c * N.i) = 0 := by linear_combination N.d * A2 - N.d * e1 + N.c * B2 - N.c * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right det.ne')
  have es : s0 = N.s0 := by
    have h : (s0 - N.s0) * (N.J * N.d + N.c * N.i) = 0 := by linear_combination N.i * A2 - N.i * e1 - N.J * B2 + N.J * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right det.ne')
  rw [eH, es] at Vs
  have h0 : 0 < N.b * N.s0 - N.H := by
    have h : 0 < N.J * (N.b * N.s0 - N.H) := by linarith [P.g, L.k0]
    exact pos_of_mul_pos_right h J0.le
  have s01 : N.s0 < 1 := Vs.s01
  have s00 : 0 < N.s0 := L.s10.trans L.s01
  have bJc : 1 ≤ N.b * N.J + N.c := by
    have h : 0 < N.b * N.J + N.c := add_pos (mul_pos L.b0 J0) L.c0
    have := mul_lt_mul_of_pos_left s01 h
    linarith [P.g]
  refine ⟨R, G, M, hR, ?_⟩
  exact Case.mk (W) (Vs) (hL) (L.a0) (L.b0) (L.m0) (L.i0) (L.d0) (L.f0) (L.c0) (L.k0) (L.iJ) (L.J1) (L.di) (L.L0) (hG) (hR) (L.es) (by linarith [P.del]) (L.s10) (P.km.le) (bJc) (L.mb) (R1) (L.e1) (L.e2) (hN) (P.H0) (H1) (P.ck) (P.am) (P.front) (P.far) (by linarith [P.S0]) (h0) (P.K) (P.tee)

/-- **Leaf (3).** `b < q (M - 1)`: the outline next to the apex edge `51`, with the apices exchanged. -/
private theorem outline51 {y : Fin 7 → ℝ³} (hm : y 5 - y 3 = a • (y 2 - y 3) + b • (y 4 - y 3) - m • (y 6 - y 3))
    (hA : y 0 - y 3 = J • (y 5 - y 3) + c • (y 4 - y 3) + k • (y 6 - y 3))
    (hB : y 1 - y 3 = i • (y 5 - y 3) - d • (y 4 - y 3) + f • (y 6 - y 3))
    (Δ : det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) ≠ 0) (L : (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).Label)
    (P : Hyps a b m i d f J c k H s0) (q : b * J < (c + k - 1) * (a - m - 1)) :
    IsLocallyRupert (univ.image y) := by
  have a0 : 0 < a := L.a0
  have b0 : 0 < b := L.b0
  have m0 : 0 < m := L.m0
  have i0 : 0 < i := L.i0
  have d0 : 0 < d := L.d0
  have f0 : 0 < f := L.f0
  have c0 : 0 < c := L.c0
  have k0 : 0 < k := L.k0
  have J1 : J < 1 := L.J1
  have J0 : 0 < J := L.i0.trans L.iJ
  have i1 : i < 1 := L.iJ.trans J1
  have s10 : 0 < s1 := L.s10
  have s01 : s1 < s0 := L.s01
  have H1 : H < 1 := L.H1
  have H0 := P.H0
  have e1 : J * H + c * s0 + k = 1 := L.e1
  have e2 : i * H - d * s0 + f = 1 := L.e2
  have s00 : 0 < s0 := s10.trans s01
  have k1 : k < 1 := by linarith [mul_pos J0 H0, mul_pos c0 s00]
  have h0 : H < b * s0 := by
    have h : 0 < J * (b * s0 - H) := by linarith [P.g]
    linarith [pos_of_mul_pos_right h J0.le]
  have fd : f ≤ d := by
    have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 i1.le) (show 1 - c - k ≤ 0 by linarith [P.ck])
    have h2 : J * (f - d) ≤ J * 0 := by linarith [P.tee]
    linarith [le_of_mul_le_mul_left h2 J0]
  have r0 : 0 < c + k - 1 := by
    rcases (show 0 ≤ c + k - 1 by linarith [P.ck]).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at q; linarith [mul_pos b0 J0]
  have M1 : 1 < a - m := by
    have h : 0 < (c + k - 1) * (a - m - 1) := (mul_pos b0 J0).trans q
    linarith [pos_of_mul_pos_right h r0.le]
  have f1 : f < 1 := by
    have h := mul_pos d0 (show 0 < a - m by linarith)
    have h2 : 0 < b * (1 - f) := by linarith [P.Np]
    linarith [pos_of_mul_pos_right h2 b0.le]
  have F2 : 0 < 1 + d - i - f := by linarith
  have neg : 0 < f + i - 1 := by
    have e : f + i - 1 = i * (1 - H) + d * s0 := by linear_combination e2
    rw [e]; exact add_pos (mul_pos i0 (sub_pos.2 H1)) (mul_pos d0 s00)
  -- `i / d > 1 / (q H)`
  have iq : d * J < i * H * (c + k - 1) := by
    have h1 : d * (H + (a - m)) < i * H * b := by
      have h2 : b * (1 - f) = b * (i * H - d * s0) := by rw [show 1 - f = i * H - d * s0 by linarith]
      have h3 := mul_lt_mul_of_pos_left h0 d0
      linarith [P.Np]
    have h4 : d * (H + (a - m)) * (c + k - 1) < i * H * b * (c + k - 1) := mul_lt_mul_of_pos_right h1 r0
    have h5 : i * H * (b * J) < i * H * ((c + k - 1) * (a - m - 1)) := mul_lt_mul_of_pos_left q (mul_pos i0 H0)
    have h6 : (d * J) * (H + (a - m)) * (c + k - 1) < (i * H * (c + k - 1)) * ((a - m - 1) * (c + k - 1)) := by
      have := mul_lt_mul_of_pos_left h4 J0
      have := mul_lt_mul_of_pos_right h5 r0
      linarith
    have h7 : (a - m - 1) * (c + k - 1) ≤ (H + (a - m)) * (c + k - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) r0.le
    have h8 : (d * J) * ((H + (a - m)) * (c + k - 1)) < (i * H * (c + k - 1)) * ((H + (a - m)) * (c + k - 1)) := by
      have h9 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (mul_nonneg i0.le H0.le) r0.le)
      linarith
    exact lt_of_mul_lt_mul_right h8 (mul_nonneg (by linarith) r0.le)
  have A1 : (1 - f) * (1 - c - J) < k * (i - d) := by
    have T1 : (1 - i) * (c + k - 1) ≤ d * J := by
      have h1 := mul_nonneg (sub_pos.2 i1).le r0.le
      have h2 := mul_nonneg J0.le f0.le
      linarith [P.tee]
    have iH : 1 - i < i * H := by
      have h : (1 - i) * (c + k - 1) < (i * H) * (c + k - 1) := T1.trans_lt iq
      exact lt_of_mul_lt_mul_right h r0.le
    have JH : 1 - J < J * H := by
      have h := mul_lt_mul_of_pos_right L.iJ (show 0 < 1 + H by linarith)
      linarith [show i < J from L.iJ]
    obtain ⟨z, ez⟩ : ∃ z, z = 1 - s0 := ⟨_, rfl⟩
    obtain ⟨h, eh⟩ : ∃ h, h = 1 - H := ⟨_, rfl⟩
    have z0 : 0 < z := by
      have s1' : s0 < 1 := by
        have e : d * (1 - s0) = 1 + d - i - f + i * (1 - H) := by linear_combination e2
        have h1 : 0 < d * (1 - s0) := by rw [e]; exact add_pos F2 (mul_pos i0 (sub_pos.2 H1))
        linarith [pos_of_mul_pos_right h1 d0.le]
      linarith
    have h0' : 0 < h := by linarith
    have qJ : c + k - 1 = c * z - J * H := by rw [ez]; linear_combination e1
    have Y0 : 0 < (1 - J) * z + J * h := add_pos (mul_pos (sub_pos.2 J1) z0) (mul_pos J0 h0')
    have XY : (c + k - 1) * H * ((1 - J) * z + J * h) < J * (h + c * (z - h)) := by
      have Yle : (1 - J) * z + J * h ≤ J * (H * z + h) := by
        have := mul_le_mul_of_nonneg_right JH.le z0.le
        linarith
      have h1 := mul_le_mul_of_nonneg_left Yle (mul_nonneg r0.le H0.le)
      have h2 : (c + k - 1) * H * (J * (H * z + h)) ≤ c * z * H * (J * (H * z + h)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ H0.le) (mul_nonneg J0.le (add_pos (mul_pos H0 z0) h0').le)
        rw [qJ]; linarith [mul_pos J0 H0]
      have cs : c * s0 < 1 := by linarith [mul_pos J0 H0]
      have e : J * (h + c * (z - h)) - c * z * H * (J * (H * z + h)) = J * h * (1 - c * s0) + c * J * z * H ^ 2 * s0 := by
        rw [eh, ez]; ring
      have p1 : 0 < J * h * (1 - c * s0) := mul_pos (mul_pos J0 h0') (sub_pos.2 cs)
      have p2 : 0 ≤ c * J * z * H ^ 2 * s0 := by positivity
      linarith
    have main : d * ((1 - J) * z + J * h) < i * (h + c * (z - h)) := by
      have h1 := mul_lt_mul_of_pos_right iq Y0
      have h2 := mul_lt_mul_of_pos_left XY i0
      have h3 : J * (d * ((1 - J) * z + J * h)) < J * (i * (h + c * (z - h))) := by linarith
      exact lt_of_mul_lt_mul_left h3 J0.le
    have e : k * (i - d) - (1 - f) * (1 - c - J) = i * (h + c * (z - h)) - d * ((1 - J) * z + J * h) := by
      have ek : k = 1 - J * H - c * s0 := by linarith
      have ef : f = 1 - i * H + d * s0 := by linarith
      rw [ek, ef, eh, ez]; ring
    linarith
  have A2 : c * (1 - i - f) < d * (k + J - 1) := by
    have e : d * (k + J - 1) - c * (1 - i - f) = c * i * (1 - H) + d * J * (1 - H) := by
      have ek : k = 1 - J * H - c * s0 := by linarith
      have ef : f = 1 - i * H + d * s0 := by linarith
      rw [ek, ef]; ring
    have := mul_pos (mul_pos c0 i0) (sub_pos.2 H1)
    have := mul_pos (mul_pos d0 J0) (sub_pos.2 H1)
    linarith
  have ND : b * (1 - f) - d * (a - m) < (c + k - 1) / J * ((a - m - 1) * (1 - f)) - d * (a - m) := by
    have h : b < (c + k - 1) * (a - m - 1) / J := (lt_div_iff₀ J0).2 q
    have := mul_lt_mul_of_pos_right h (sub_pos.2 f1)
    have e : (c + k - 1) * (a - m - 1) / J * (1 - f) = (c + k - 1) / J * ((a - m - 1) * (1 - f)) := by ring
    linarith
  have A3 : J * (b * (1 - f) - d * (a - m)) ≤ (c + k - 1) * (i * (a - m) + f - 1) := by
    have h := mul_lt_mul_of_pos_left ND J0
    have e : J * ((c + k - 1) / J * ((a - m - 1) * (1 - f)) - d * (a - m)) = (c + k - 1) * ((a - m - 1) * (1 - f)) - J * (d * (a - m)) := by
      field_simp
    have e' : (c + k - 1) * (i * (a - m) + f - 1) - ((c + k - 1) * ((a - m - 1) * (1 - f)) - J * (d * (a - m)))
        = (a - m) * (d * J + (c + k - 1) * (i + f - 1)) := by ring
    have := mul_pos (show 0 < a - m by linarith) (add_pos (mul_pos d0 J0) (mul_pos r0 neg))
    linarith
  have A4 : J * (b * f - d * m) ≤ (c + k - 1) * (f * (a - 1) - m * (1 - i)) := by
    have L0 : d * m < b * f := L.L0
    have h1 : (a - 1) * (b * f - d * m) ≤ b * (f * (a - 1) - m * (1 - i)) := by
      have := mul_nonneg m0.le (show 0 ≤ d * (a - 1) - b * (1 - i) by linarith [P.K])
      linarith
    have h2 : b * J ≤ (c + k - 1) * (a - 1) := by
      have := mul_nonneg r0.le m0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (sub_pos.2 L0).le
    have h4 := mul_le_mul_of_nonneg_left h1 r0.le
    have h5 : b * (J * (b * f - d * m)) ≤ b * ((c + k - 1) * (f * (a - 1) - m * (1 - i))) := by linarith
    exact le_of_mul_le_mul_left h5 b0
  have m1 : m ≠ 0 := m0.ne'
  have key := bipyramidOutlineNextToApexEdge51Locally (fun j => y (Equiv.swap (5 : Fin 7) 6 j)) (a / m) (b / m) (1 / m) f d i k c J
  have s5 : Equiv.swap (5 : Fin 7) 6 5 = 6 := Equiv.swap_apply_left _ _
  have s6 : Equiv.swap (5 : Fin 7) 6 6 = 5 := Equiv.swap_apply_right _ _
  have so : ∀ j : Fin 7, j ≠ 5 → j ≠ 6 → Equiv.swap (5 : Fin 7) 6 j = j := fun j h h' => Equiv.swap_apply_of_ne_of_ne h h'
  simp only [s5, s6, so 0 (by decide) (by decide), so 1 (by decide) (by decide), so 2 (by decide) (by decide),
    so 3 (by decide) (by decide), so 4 (by decide) (by decide)] at key
  have himg : (univ.image fun i => (1 : ℝ³ ≃ₗ[ℝ] ℝ³) (y (Equiv.swap (5 : Fin 7) 6 i))) = univ.image y := by
    ext v
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨j, h⟩ => ⟨_, h⟩, fun ⟨j, h⟩ => ⟨Equiv.swap (5 : Fin 7) 6 j, by rw [Equiv.swap_apply_self]; exact h⟩⟩
  rw [← himg]
  refine key ?_ ?_ ?_ ?_ k0 k1 (by linarith) d0 J0 (one_div_pos.2 m0) f0 ?_ ?_ (by linarith) A1 (by linarith [A2]) ?_ ?_ 1
  · have e : (a / m) • (y 2 - y 3) + (b / m) • (y 4 - y 3) - (1 / m) • (y 5 - y 3)
        = m⁻¹ • (a • (y 2 - y 3) + b • (y 4 - y 3) - (y 5 - y 3)) := by module
    rw [e, eq_inv_smul_iff₀ m1, hm]; abel
  · rw [hA]; abel
  · rw [hB]; abel
  · intro h
    apply Δ
    have e : det3 (y 6 - y 3) (y 4 - y 3) (y 5 - y 3) = -det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) := by
      simp only [det3]; ring
    rw [e] at h; exact neg_eq_zero.1 h
  · rw [div_mul_eq_mul_div, lt_div_iff₀ m0]; exact L.L0
  · have e : d * (1 / m) = d / m := by ring
    have e' : b / m * i = b * i / m := by ring
    rw [e, e']; exact div_lt_div_of_pos_right (by linarith [show d < i * b from L.di]) m0
  · have e : k * 0 = (0 : ℝ) := mul_zero _
    have e1' : J * (b / m * (1 - f) - d * (a / m - 1)) = J * (b * (1 - f) - d * (a - m)) / m := by field_simp
    have e2' : (k + c - 1) * (i * (a / m - 1) - 1 / m * (1 - f)) = (c + k - 1) * (i * (a - m) + f - 1) / m := by field_simp; ring
    rw [e1', e2']; exact div_le_div_of_nonneg_right A3 m0.le
  · have e1' : J * (b / m * f - d) = J * (b * f - d * m) / m := by field_simp
    have e2' : (k + c - 1) * (a / m * f + i - f * (1 / m) - 1) = (c + k - 1) * (f * (a - 1) - m * (1 - i)) / m := by field_simp; ring
    rw [e1', e2']; exact div_le_div_of_nonneg_right A4 m0.le

/-- A number `th` for the five rows: any one with `th ≤ b / c` and `th ≤ b S0 / (H (b J + c))`, one of the two strict (the first one if `w = 0`). -/
def Good (a b m J c k H s0 s1 R th : ℝ) : Prop :=
  0 ≤ th ∧ c * th ≤ b ∧ th * (H * (b * J + c)) ≤ b * (H + m - b * s0) ∧ (c * th < b ∨ b * (1 - k) < c * m) ∧ Side a b m J c k H s0 s1 R th

/-- **K2** on one case. -/
theorem Case.k2 {U V : Fin 5 → ℝ³} {G N : ℝ} (C : Case x U V a b m i d f J c k R H s0 s1 G N) (Np : 0 < N) (de : 0 < R - b * s1)
    (good : ∃ th, Good a b m J c k H s0 s1 R th) : False := by
  obtain ⟨th, th0, cth, hB, strict, S1, S2, S3⟩ := good
  have b0 := C.b0
  have m0 := C.m0
  have h0 := C.h0
  have J0 : 0 < J := C.i0.trans C.iJ
  have HB : 0 < H * (b * J + c) := mul_pos C.H0 (add_pos (mul_pos b0 J0) C.c0)
  have F3 : H * (b * J + c) = (b * (1 - k) - c * m) + c * (H + m - b * s0) := by linear_combination b * C.e1
  have hT : (b - m * ((1 - J - c) / k)) * k = b * k - m * (1 - J - c) := by have := C.k0.ne'; field_simp
  obtain ⟨be, ebe⟩ : ∃ be, be = b - c * th := ⟨_, rfl⟩
  have be0 : 0 ≤ be := by linarith
  have S0p : 0 < H + m - b * s0 := by
    rw [ebe] at be0
    rcases lt_or_ge 0 (H + m - b * s0) with h | h
    · exact h
    have t0 : th = 0 := by
      have h1 : th * (H * (b * J + c)) ≤ 0 := hB.trans (mul_nonpos_of_nonneg_of_nonpos b0.le h)
      exact le_antisymm (nonpos_of_mul_nonpos_left h1 HB) th0
    rw [t0, zero_mul] at S1; linarith
  rw [← ebe] at S2 S3
  -- `b nu - h0 be`
  have key : b * (m - (1 - k) * th) - (b * s0 - H) * be = b * (H + m - b * s0) - th * (H * (b * J + c)) := by
    rw [ebe]; linear_combination (b * th) * C.e1
  have nb : 0 ≤ b * (m - (1 - k) * th) - (b * s0 - H) * be := by rw [key]; linarith
  have x0 : 0 ≤ (m - (1 - k) * th) + be * ((H + m - b * s0) - (b * s0 - H)) / b := by
    have e : (m - (1 - k) * th) + be * ((H + m - b * s0) - (b * s0 - H)) / b
        = (b * (m - (1 - k) * th) - (b * s0 - H) * be + be * (H + m - b * s0)) / b := by field_simp; ring
    rw [e]; exact div_nonneg (add_nonneg nb (mul_nonneg be0 S0p.le)) b0.le
  have h := C.k2rows Np S0p de th ((th * (J * b * ((b - m * ((1 - J - c) / k)) - 1) + c * (b - m * ((1 - J - c) / k))) - b) / (R - b * s1))
    ((m - (1 - k) * th) + be * ((H + m - b * s0) - (b * s0 - H)) / b) _ _ (b - m * ((1 - J - c) / k)) th0 hT
    (div_mul_cancel₀ _ de.ne') (div_nonneg (by linarith) de.le) x0 rfl rfl S2 S3
  rw [← ebe] at h
  -- the sum is minus two squares
  obtain ⟨z, ez⟩ : ∃ z : ℝ³, z = b • (x 4 - x 3) - (b * s0 - H) • (x 6 - x 3) := ⟨_, rfl⟩
  have zz : ⟪z, z⟫ = b * b * ⟪x 4 - x 3, x 4 - x 3⟫ - 2 * b * (b * s0 - H) * ⟪x 4 - x 3, x 6 - x 3⟫
      + (b * s0 - H) * (b * s0 - H) * ⟪x 6 - x 3, x 6 - x 3⟫ := by
    rw [ez]
    generalize x 4 - x 3 = e
    generalize x 6 - x 3 = g
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm e g]
    ring
  have h' : 0 ≤ -(be / b) * ⟪z, z⟫ - (H + m - b * s0) / b * (b * (m - (1 - k) * th) - (b * s0 - H) * be) * ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine h.trans_eq ?_
    rw [zz]; field_simp; ring
  have Δ := C.W.pos.2.2.2.2.2.2.2
  have ne : ∀ α β : ℝ, β ≠ 0 ∨ α ≠ 0 → 0 < ⟪α • (x 4 - x 3) - β • (x 6 - x 3), α • (x 4 - x 3) - β • (x 6 - x 3)⟫ := by
    intro α β hh
    have e : vw x ![0, α, -β] = α • (x 4 - x 3) - β • (x 6 - x 3) := by
      unfold vw view
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, zero_add, neg_smul, ← sub_eq_add_neg]
    have := C.indep ![0, α, -β] (by
      rcases hh with hh | hh
      exacts [.inr (.inr (neg_ne_zero.2 hh)), .inr (.inl hh)])
    rw [e] at this
    exact lt_of_le_of_ne real_inner_self_nonneg this.symm
  have gg : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    have := ne 0 (-1) (.inl (by norm_num))
    rwa [zero_smul, zero_sub, neg_smul, neg_neg, one_smul] at this
  have zp : 0 < ⟪z, z⟫ := by rw [ez]; exact ne _ _ (.inr b0.ne')
  have t2 : 0 ≤ (H + m - b * s0) / b * (b * (m - (1 - k) * th) - (b * s0 - H) * be) * ⟪x 6 - x 3, x 6 - x 3⟫ :=
    mul_nonneg (mul_nonneg (div_pos S0p b0).le nb) gg.le
  have t1 : 0 ≤ be / b * ⟪z, z⟫ := mul_nonneg (div_nonneg be0 b0.le) zp.le
  rcases be0.lt_or_eq with hbe | hbe
  · have := mul_pos (div_pos hbe b0) zp
    linarith
  · have w : b * (1 - k) < c * m := strict.resolve_left (by linarith)
    have n : 0 < b * (m - (1 - k) * th) - (b * s0 - H) * be := by
      have e : (b * (m - (1 - k) * th) - (b * s0 - H) * be) * c = b * (c * m - b * (1 - k)) := by
        have h1 : c * th = b := by linarith
        rw [← hbe]
        linear_combination (-(b * (1 - k))) * h1
      have h1 := mul_pos b0 (sub_pos.2 w)
      exact pos_of_mul_pos_left (e ▸ h1) C.c0.le
    have := mul_pos (mul_pos (div_pos S0p b0) n) gg
    linarith

/-- **The combined theorem.** `N > 0`: locally Rupert, if the one condition holds in the leaf `S0 ≥ psi h`, `b s1 < R`. -/
theorem isLocallyRupert_of_side (hx : HasBipyramidNumbers x a b m i d f J c k H s0 s1) (P : Hyps a b m i d f J c k H s0)
    (side : ∀ R : ℝ, (1 - i) * R = f - d * s1 → b * s1 < R → (i * b - d) * (1 - H) ≤ (H + m - b * s0) * d →
      ∃ th, Good a b m J c k H s0 s1 R th) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => A (x j)) := by
  intro A
  by_contra hL
  obtain ⟨U, V, W, L⟩ := exists_ring hx
  obtain ⟨R, G, M, hR, C⟩ := case_of (W.map A) L P hL
  have Np : 0 < M := C.N0' P.Np
  rcases le_or_gt R (b * s1) with big | de
  · exact C.lemmaB Np big
  have de' : 0 < R - b * s1 := sub_pos.2 de
  rcases lt_or_ge ((H + m - b * s0) * d) ((i * b - d) * (1 - H)) with low | high
  swap
  · exact C.k2 Np de' (side R hR de high)
  rcases le_or_gt ((c + k - 1) * (a - m - 1)) (b * J) with q | q
  · exact C.lstar de' low q
  · exact hL (outline51 C.W.hm C.W.hA C.W.hB C.W.pos.2.2.2.2.2.2.2 L P q)

/-- The numeric hypotheses are satisfiable. -/
example : ∃ a b m i d f J c k H s0 s1 R th : ℝ, (⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ : Nums).Label ∧ Hyps a b m i d f J c k H s0 ∧
    (1 - i) * R = f - d * s1 ∧ b * s1 < R ∧ (i * b - d) * (1 - H) ≤ (H + m - b * s0) * d ∧ Good a b m J c k H s0 s1 R th := by
  refine ⟨(1397/50), (1193/50), (1763/100), (114/125), (917/5000), (1357/10000), (471/500), (1273/1000), (541/20000), (127869293/133373880), (121933/2222898), (27451/613306), (17770707/12266120), (343687122114725/18979894898576), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  · norm_num
  · norm_num
  · norm_num
  · unfold Good Side; norm_num

end MinimalityExtra.PositiveSecondHeight
