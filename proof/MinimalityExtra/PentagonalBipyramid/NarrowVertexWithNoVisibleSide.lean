module

public import MinimalityExtra.PentagonalBipyramid.NarrowVertexNumbers
public import MinimalityExtra.PentagonalBipyramid.ViewNextToTheApexVertex

/-!
# A narrow vertex: the faces at the apices seen from the neighbor are not both hidden, and `125` is not visible

The solids of `Nums.AltB` with `m < b` and `b (1 - i) ≤ d (a - 1)` are locally Rupert (`altB_nonpos`), and so is every image of them under a
linear bijection. Each case uses one theorem of `MinimalityExtra`, mostly with the vertices in another order.

The signs: `M = b (1 - f) + d (m - a)` is the sign of the face `126` on `x 5 - x 3`, and `1 - f - i (a - m)` is the sign of its value on
`x 4 - x 3`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra FiveRows
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.EdgeViewOfABipyramid (rename)
open MinimalityExtra.CentersOfABipyramid (rot rot_inj)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

/-! ## Numbers -/

/-- `c + k < 1`: `1 - c - k` is at least `J (b - m)`. -/
theorem NarrowB.ck {N : Nums} (L : N.Label) (A : N.AltB) (mb : N.m < N.b) : N.c + N.k < 1 := by
  linarith [mul_pos L.J0 (sub_pos.2 mb), A.2.1]

theorem NarrowB.a_gt_one {N : Nums} (L : N.Label) (K : N.b * (1 - N.i) ≤ N.d * (N.a - 1)) : 1 < N.a := by
  have h := (mul_pos L.b0 (sub_pos.2 L.i1)).trans_le K
  exact sub_pos.1 (pos_of_mul_pos_right h L.d0.le)

/-- With `1 - f ≥ i (a - m)` and `M = 0`, or with `M < 0`: the sign conditions of the case `v ≥ 0`. -/
theorem NarrowB.m_ge_a {a b m i d f : ℝ} (b0 : 0 < b) (di : d < i * b) (v : i * (a - m) ≤ 1 - f) (M : b * (1 - f) + d * (m - a) ≤ 0) :
    a ≤ m ∧ (b * (1 - f) + d * (m - a) < 0 → a < m) := by
  have h : (a - m) * (i * b - d) ≤ b * (1 - f) + d * (m - a) := by
    linarith [mul_le_mul_of_nonneg_left v b0.le]
  have D : 0 < i * b - d := sub_pos.2 di
  refine ⟨sub_nonpos.1 (nonpos_of_mul_nonpos_left (h.trans M) D), fun s => sub_neg.1 ?_⟩
  exact neg_of_mul_neg_left (h.trans_lt s) D.le

/-- The apex edge at `2`: `y > m - a + R`, where `(1 - J) R = c s1 + k`. -/
theorem NarrowB.apex_bound {a b m J c k s1 R : ℝ} (J1 : J < 1) (c0 : 0 < c) (k0 : 0 < k) (R1 : 1 - J < c * s1 + k) (b0 : 0 < b)
    (am : a < m) (D : b * (J + k - 1) ≤ c * (a - 1 - m)) (hR : (1 - J) * R = k + c * s1) : R + m < a + b * s1 := by
  have j0 : 0 < 1 - J := sub_pos.2 J1
  have R1' : 1 < R := by
    refine lt_of_mul_lt_mul_left (a := 1 - J) ?_ j0.le
    linarith
  have h1 : c * (1 + m - a) ≤ b * (1 - J - k) := by linarith
  have h2 : c < c * (1 + m - a) := by
    have := mul_lt_mul_of_pos_left (show 1 < 1 + m - a by linarith) c0
    linarith
  have h3 : c < b * (1 - J) := by
    have := mul_pos b0 k0
    linarith
  have h4 := mul_lt_mul_of_pos_right h3 (sub_pos.2 R1')
  have e : c * (b * s1) = b * (1 - J - k) + b * (1 - J) * (R - 1) := by linear_combination (-b) * hR
  refine lt_of_mul_lt_mul_left (a := c) ?_ c0.le
  linarith

/-- The end of the tree: if `W1 ≤ 0`, then `J (f - d) > (1 - i) (1 - c - k)`. -/
theorem NarrowB.ring_side {b m i d f J c k H s0 s1 : ℝ} (b0 : 0 < b) (c0 : 0 < c) (k0 : 0 < k) (i0 : 0 < i) (iJ : i < J) (J1 : J < 1) (di : d < i * b)
    (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k)
    (s00 : 0 < s0) (s01 : s0 < 1) (H0 : 0 < H) (H1 : H < 1) (mb : b * s1 < m) (D1 : 0 < c * (1 - i) + d * (1 - J))
    (Y : J * (b - m) ≤ 1 - c - k) (z0 : m < b * s0) (W1 : b * (1 - k) * (H + m - b * s0) ≤ c * m * H) :
    (1 - i) * (1 - c - k) < J * (f - d) := by
  by_contra hf
  rw [not_lt] at hf
  have J0 : 0 < J := i0.trans iJ
  have p0 : 0 < 1 - s0 := sub_pos.2 s01
  have h0 : 0 < 1 - H := sub_pos.2 H1
  have z0' : 0 < b * s0 - m := sub_pos.2 z0
  have hf' : f = 1 + d * s0 - i * H := by linarith
  have hk : k = 1 - J * H - c * s0 := by linarith
  have pd : J * (1 - H) + (1 - i) * c * (1 - s0) ≤ J * d * (1 - s0) := by
    have e : J * (f - d) - (1 - i) * (1 - c - k) = J * (1 - H) - J * d * (1 - s0) + (1 - i) * c * (1 - s0) := by
      rw [hf', hk]; ring
    linarith
  -- `I = H - c p / J`
  have YH : J * (b - m) ≤ J * H - c * (1 - s0) := by linarith
  have bp : b * (1 - s0) ≤ H - (b * s0 - m) := by
    have h : J * (b - m) ≤ J * H := by linarith [mul_pos c0 p0]
    have := le_of_mul_le_mul_left h J0
    linarith
  have one : 1 - H < i * (H - (b * s0 - m)) := by
    have h1 : J * b * (1 - s0) + c * (1 - s0) ≤ J * (H - (b * s0 - m)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 i0.le
    have h3 := mul_lt_mul_of_pos_right di (mul_pos J0 p0)
    refine lt_of_mul_lt_mul_left (a := J) ?_ J0.le
    linarith [mul_pos c0 p0]
  have zD : (b * s0 - m) * (c * (1 - i) + d * (1 - J)) < b * (J - i) * (1 - H) := by
    have e : (s0 - s1) * (c * (1 - i) + d * (1 - J)) = (J - i) * (1 - H) := by
      rw [sub_mul, es, hf', hk]; ring
    have h := mul_lt_mul_of_pos_right (show b * s0 - m < b * (s0 - s1) by linarith) D1
    rw [mul_assoc b, e] at h
    linarith
  have pD : (1 - J) * (1 - H) < (1 - s0) * (c * (1 - i) + d * (1 - J)) := by
    have h1 := mul_le_mul_of_nonneg_left pd (sub_pos.2 J1).le
    have h2 := mul_pos (mul_pos (sub_pos.2 (iJ.trans J1)) c0) p0
    refine lt_of_mul_lt_mul_left (a := J) ?_ J0.le
    linarith
  have zJ : (b * s0 - m) * (1 - J) < b * (1 - s0) * (J - i) := by
    have h1 := mul_lt_mul_of_pos_left pD z0'
    have h2 := mul_lt_mul_of_pos_left zD p0
    refine lt_of_mul_lt_mul_right (a := 1 - H) ?_ h0.le
    linarith
  have zi : (b * s0 - m) * (1 - i) < (J - i) * H := by
    have := mul_le_mul_of_nonneg_right bp (sub_pos.2 iJ).le
    linarith
  have zq : J * H ^ 2 < (b * s0 - m) * (1 - k) := by
    have e : b * (1 - k) * (H + m - b * s0) - c * m * H = b * (J * H ^ 2) - (b * s0 - m) * (b * (1 - k) - c * H) := by
      rw [hk]; ring
    have h := mul_pos (mul_pos z0' c0) H0
    refine lt_of_mul_lt_mul_left (a := b) ?_ b0.le
    linarith
  have q0 : 0 < 1 - k := by linarith [mul_pos J0 H0, mul_pos c0 s00]
  have two : J * H * (1 - J) < (J - i) * (c * s0) := by
    have h1 := mul_lt_mul_of_pos_right zi q0
    have h2 := mul_lt_mul_of_pos_right zq (sub_pos.2 (iJ.trans J1))
    have h3 : H * (J * H * (1 - i)) < H * ((J - i) * (1 - k)) := by linarith
    have h4 := lt_of_mul_lt_mul_left h3 H0.le
    have e : (J - i) * (1 - k) = (J - i) * (J * H) + (J - i) * (c * s0) := by rw [hk]; ring
    linarith
  have one' : (1 - H) * (1 - k) < i * H * (c * s0) := by
    have h1 := mul_lt_mul_of_pos_right one q0
    have h2 := mul_lt_mul_of_pos_left zq i0
    have e : i * H * (c * s0) = i * H * (1 - k) - i * (J * H ^ 2) := by rw [hk]; ring
    linarith
  have sum : J * H * (1 - J * H) < c * s0 * (J * H - (1 - H)) := by
    have h := mul_lt_mul_of_pos_left two H0
    have e : (1 - H) * (1 - k) = (1 - H) * (J * H) + (1 - H) * (c * s0) := by rw [hk]; ring
    linarith
  have JH0 := mul_pos J0 H0
  have JH1 : J * H < 1 := (mul_lt_of_lt_one_right J0 H1).trans J1
  have le : c * s0 ≤ 1 - J * H := by linarith
  have := mul_le_mul_of_nonneg_right le (mul_pos c0 s00).le
  have a1 := mul_le_mul_of_nonneg_left (show J * H - (1 - H) ≤ J * H by linarith) (mul_pos c0 s00).le
  have a2 := mul_le_mul_of_nonneg_right le JH0.le
  linarith

/-- **The early wall** for `m = a` and `f = 1`: the inequalities for `J_behind'`. -/
theorem NarrowB.tie_ineqs {b m i d J c k H s0 s1 : ℝ} (b1 : 1 < b) (c0 : 0 < c) (k0 : 0 < k) (i0 : 0 < i) (iJ : i < J) (J1 : J < 1) (id : i ≤ d)
    (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 = 0) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * 1 - (1 - i) * k)
    (s01 : s0 < 1) (H1 : H < 1) (R1 : 1 - J < c * s1 + k) (s11 : s1 < 1) (mb : b * s1 < m) (nb : m < b)
    (K : b * (1 - i) ≤ d * (m - 1)) (m1 : 1 < m) (z0 : m < b * s0)
    (X : 0 ≤ (1 - b) * k + m * (1 - J - c)) (Y : J * (b - m) ≤ 1 - c - k) :
    b * s0 - H ≤ m ∧ (1 - J - c) * (b * s0 - H) ≤ k * (b - 1) ∧ (1 - c - k) + J * (b * s0 - H) ≤ J * b ∧
      c * m * (b - m) ≤ (b * (1 - k) - c * m) * (m - (b * s0 - H)) := by
  have J0 : 0 < J := i0.trans iJ
  have b0 : 0 < b := zero_lt_one.trans b1
  have d0 : 0 < d := i0.trans_le id
  have p0 : 0 < 1 - s0 := sub_pos.2 s01
  have h0 : 0 < 1 - H := sub_pos.2 H1
  have z0' : 0 < b * s0 - m := sub_pos.2 z0
  have s00 : 0 < s0 := pos_of_mul_pos_right (a := b) (by linarith) b0.le
  have hk : k = 1 - J * H - c * s0 := by linarith
  have iH : i * H = d * s0 := by linarith
  have H0 : 0 < H := pos_of_mul_pos_right (a := i) (iH ▸ mul_pos d0 s00) i0.le
  have s0H : s0 ≤ H := by
    have := mul_le_mul_of_nonneg_right id s00.le
    exact le_of_mul_le_mul_left (by linarith) i0
  have YH : J * (b - m) ≤ J * H - c * (1 - s0) := by linarith
  have bp : b * (1 - s0) ≤ H - (b * s0 - m) := by
    have h : J * (b - m) ≤ J * H := by linarith [mul_pos c0 p0]
    have := le_of_mul_le_mul_left h J0
    linarith
  have S0 : 0 < H - (b * s0 - m) := (mul_pos b0 p0).trans_le bp
  have A0 : 0 < 1 - J - c := by
    refine pos_of_mul_pos_right (a := m) ?_ (by linarith)
    linarith [mul_pos (sub_pos.2 b1) k0]
  have Ak : 1 - J - c < k := by
    have := mul_lt_of_lt_one_right c0 s11
    linarith
  -- `D' = i H - 1 + i`
  have dm : d * m < b * (i * H) := by
    have := mul_lt_mul_of_pos_left z0 d0
    rw [iH]; linarith
  have D' : d < b * (i * H - 1 + i) := by linarith
  have D0 : 0 < i * H - 1 + i := pos_of_mul_pos_right (d0.trans D') b0.le
  have half : 1 < 2 * i := by
    have := mul_lt_of_lt_one_right i0 H1
    linarith
  have AiH : (1 - J - c) * (1 - i * H) < (1 - i) * k := by
    have h1 : (1 - J - c) * (i * (1 - H)) ≤ (1 - J) * (i * (1 - H)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_pos i0 h0).le
    have h2 : (1 - J) * i ≤ (1 - i) * J := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 h0.le
    have h4 := mul_pos (mul_pos (sub_pos.2 (iJ.trans J1)) c0) p0
    have e : (1 - i) * k = (1 - i) * (1 - J - c) + (1 - i) * J * (1 - H) + (1 - i) * c * (1 - s0) := by rw [hk]; ring
    linarith
  have di : i * H < d := by
    have := mul_lt_of_lt_one_right d0 s01
    linarith
  have h1 : (1 - J - c) * (b * s0 - H) ≤ k * (b - 1) := by
    have kA : 0 ≤ k - (1 - J - c) * s0 := by
      have := mul_lt_of_lt_one_right A0 s01
      linarith
    have a1 := mul_le_mul_of_nonneg_right D'.le kA
    have a2 : (1 - J - c) * (1 - i * H) * H ≤ (1 - i) * k * H := mul_le_mul_of_nonneg_right AiH.le H0.le
    have a3 : (1 - i) * k * H ≤ (1 - i) * k :=
      mul_le_of_le_one_right (mul_pos (sub_pos.2 (iJ.trans J1)) k0).le H1.le
    have a4 : k * (1 - i) ≤ k * (d - (i * H - 1 + i)) := mul_le_mul_of_nonneg_left (by linarith) k0.le
    have e : d * (k - (1 - J - c) * s0) - (i * H - 1 + i) * (k - (1 - J - c) * H) =
        k * (d - (i * H - 1 + i)) - (1 - J - c) * (1 - i * H) * H := by linear_combination (1 - J - c) * iH
    have a5 : 0 ≤ (i * H - 1 + i) * (b * (k - (1 - J - c) * s0) - (k - (1 - J - c) * H)) := by linarith
    have := nonneg_of_mul_nonneg_right a5 D0
    linarith
  have h2 : (1 - c - k) + J * (b * s0 - H) ≤ J * b := by
    linarith [mul_nonneg (mul_nonneg J0.le b0.le) p0.le, mul_pos c0 p0]
  refine ⟨by linarith, h1, h2, ?_⟩
  have JH1 : 1 - J < J * H := by
    have a1 : J * (1 - i) < J * (i * H) := mul_lt_mul_of_pos_left (by linarith) J0
    have a2 : i * (1 - J) ≤ J * (1 - i) := by linarith
    exact lt_of_mul_lt_mul_left (a := i) (by linarith) i0.le
  have JHm : c * m < J * H * (m - 1) := by
    have a1 := mul_le_mul_of_nonneg_right K s00.le
    have a2 : b * s0 * (1 - i) ≤ i * H * (m - 1) := by rw [iH]; linarith
    have a3 := mul_lt_mul_of_pos_right z0 (sub_pos.2 (iJ.trans J1))
    have a4 : m * (i * (1 - J)) ≤ m * (J * (1 - i)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have a5 := mul_le_mul_of_nonneg_left a2 J0.le
    have a6 : c * m < (1 - J) * m := mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have a7 := mul_le_mul_of_nonneg_left a3.le J0.le
    have a8 : m * (1 - J) ≤ J * H * (m - 1) := by
      refine le_of_mul_le_mul_left ?_ i0
      linarith
    linarith
  have n0 : 0 < b - m := sub_pos.2 nb
  have nA : (b - 1) * J * (1 - H) ≤ (1 - (b - m)) * (1 - J - c) := by
    have e : (b - 1) * k = (b - 1) * (1 - J - c) + (b - 1) * J * (1 - H) + (b - 1) * c * (1 - s0) := by rw [hk]; ring
    linarith [mul_nonneg (mul_nonneg (sub_pos.2 b1).le c0.le) p0.le]
  have n1 : 0 < 1 - (b - m) := by
    refine pos_of_mul_pos_left (b := 1 - J - c) ?_ A0.le
    exact lt_of_lt_of_le (mul_pos (mul_pos (sub_pos.2 b1) J0) h0) nA
  have zD : (b * s0 - m) * (i * (1 - J)) < b * (J - i) * (1 - H) := by
    have D1 : i * (1 - J) ≤ c * (1 - i) + d * (1 - J) := by
      have := mul_le_mul_of_nonneg_right id (sub_pos.2 J1).le
      linarith [mul_pos c0 (sub_pos.2 (iJ.trans J1))]
    have D10 : 0 < c * (1 - i) + d * (1 - J) := (mul_pos i0 (sub_pos.2 J1)).trans_le D1
    have e : (s0 - s1) * (c * (1 - i) + d * (1 - J)) = (J - i) * (1 - H) := by
      rw [sub_mul, es, hk]; linear_combination (J - 1) * iH
    have h := mul_lt_mul_of_pos_right (show b * s0 - m < b * (s0 - s1) by linarith) D10
    rw [mul_assoc b, e] at h
    have := mul_le_mul_of_nonneg_left D1 z0'.le
    linarith
  have bz : (b - 1) * (b * s0 - m) ≤ b * (1 - (b - m)) := by
    have iJ' : J - i ≤ i * J := by
      have := mul_le_mul_of_nonneg_right half.le (show 0 ≤ 1 + J by linarith)
      linarith
    have a1 := mul_lt_mul_of_pos_left zD (mul_pos (sub_pos.2 b1) J0)
    have a2 := mul_le_mul_of_nonneg_left nA (mul_pos b0 (sub_pos.2 iJ)).le
    have a3 : (1 - (b - m)) * (1 - J - c) ≤ (1 - (b - m)) * (1 - J) := mul_le_mul_of_nonneg_left (by linarith) n1.le
    have a4 := mul_le_mul_of_nonneg_left a3 (mul_pos b0 (sub_pos.2 iJ)).le
    have a5 : (b - 1) * (b * s0 - m) * (i * J) < b * (J - i) * (1 - (b - m)) := by
      refine lt_of_mul_lt_mul_right (a := 1 - J) ?_ (sub_pos.2 J1).le
      linarith
    have a6 := mul_le_mul_of_nonneg_left iJ' (mul_pos (sub_pos.2 b1) z0').le
    refine le_of_mul_le_mul_right (a := J - i) ?_ (sub_pos.2 iJ)
    linarith
  have S : (b - 1) * (b - m) ≤ b * (H - (b * s0 - m)) := by
    linarith [mul_le_mul_of_nonneg_left s0H b0.le]
  have e : b * (1 - k) - c * m = b * (J * H) + c * (b * s0 - m) := by rw [hk]; ring
  rw [e, show m - (b * s0 - H) = H - (b * s0 - m) by ring]
  have a1 : c * m ≤ J * H * (b - 1) := by
    have := mul_le_mul_of_nonneg_left (show m - 1 ≤ b - 1 by linarith) (mul_pos J0 H0).le
    linarith
  have a2 := mul_le_mul_of_nonneg_right a1 n0.le
  have a3 := mul_le_mul_of_nonneg_left S (mul_pos J0 H0).le
  have a4 := mul_nonneg (mul_nonneg c0.le z0'.le) S0.le
  linarith

/-! ## The solids -/

/-- **A face visible at the apex vertex**: `b s0 ≤ m`. The sign of `K` is not used. -/
theorem NarrowB.visible (R : N.Ring x U V) (L : N.Label) (mb : N.m < N.b) (ck : N.c + N.k < 1) (z : N.b * N.s0 ≤ N.m) : Loc x := by
  have s01 := s0_lt_one_of_faces R L
  have H0 := apexHeight_pos L.J0 L.c0 s01 L.e1 ck
  have J0 := L.J0
  have i0 := L.i0
  have c0 := L.c0
  have d0 := L.d0
  obtain ⟨R', H', s0', s1', G, M, u, v, F, I, h⟩ := RingAndQuadrilateral.exists_faceLetters R
  have Q : N.J * N.d + N.i * N.c ≠ 0 := (add_pos (mul_pos J0 d0) (mul_pos i0 c0)).ne'
  have D : N.c * (1 - N.i) + N.d * (1 - N.J) ≠ 0 := (add_pos (mul_pos c0 (sub_pos.2 L.i1)) (mul_pos d0 (sub_pos.2 L.J1))).ne'
  have hH : H' = N.H := mul_right_cancel₀ Q (by linear_combination N.d * h.e016A - N.d * L.e1 + N.c * h.e016B - N.c * L.e2)
  have hs : s0' = N.s0 := mul_right_cancel₀ Q (by linear_combination N.i * h.e016A - N.i * L.e1 - N.J * h.e016B + N.J * L.e2)
  have h1 : s1' = N.s1 := mul_right_cancel₀ D (by linear_combination h.e015s - L.es)
  rw [hH, hs, h1] at h
  have I0 : 0 < I := by
    refine pos_of_mul_pos_left (b := N.J) ?_ J0.le
    rw [h.e046]; linarith
  have Fk : F < 1 := by
    refine lt_of_mul_lt_mul_right (a := N.k) ?_ L.k0.le
    rw [h.e045, one_mul]
    linarith [mul_lt_of_lt_one_right c0 L.s11, L.R1]
  have mF : N.m * F < N.b := (mul_lt_of_lt_one_right L.m0 Fk).trans mb
  exact bipyramidWithAVisibleFaceAtTheApexVertexIsLocallyRupert x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h I0 mb mF L.mb z (.inl H0)

/-- **An apex edge at a narrow vertex**: `M > 0`. -/
theorem NarrowB.apexEdge (R : N.Ring x U V) (L : N.Label) (nar : N.m < N.a - 1 + N.b) (ck : N.c + N.k < 1)
    (M : 0 < N.b * (1 - N.f) + N.d * (N.m - N.a)) : Loc x := by
  let σ : Fin 7 → Fin 7 := ![4, 3, 2, 1, 0, 5, 6]
  have hσ : Function.Injective σ := by decide
  refine Loc.of_comp hσ (bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert (fun i => x (σ i)) ![U 3, U 2, 0, 0, 0] ![V 3, V 2, V 1, 0, V 4]
    (rename R.a3 σ (by decide)) (rename R.a2 σ (by decide)) (rename R.b3 σ (by decide)) (rename R.b2 σ (by decide)) (rename R.b1 σ (by decide))
    (rename R.b4 σ (by decide)) ?_ ?_ ?_)
  · change 0 ≤ det3 (x 5 - x 4) (x 6 - x 4) (x 3 - x 4) * det3 (x 5 - x 4) (x 6 - x 4) (x 2 - x 4)
    have key : ∀ {C p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g →
        N.a * (det3 (p - e) (g - e) (0 - e) * det3 (p - e) (g - e) (C - e)) = (N.a - 1 + N.b - N.m) * (det3 p e g * det3 p e g) := fun {C p e g} h => by
      have hC : C = N.a⁻¹ • (p - N.b • e + N.m • g) := by
        have := L.a0.ne'
        rw [h]; match_scalars <;> field_simp <;> ring
      have := L.a0.ne'
      clear h; subst hC
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; field_simp; ring
    have h := key R.hm
    simp only [sub_sub_sub_cancel_right, zero_sub, neg_sub] at h
    refine nonneg_of_mul_nonneg_right (a := N.a) (h ▸ mul_nonneg (by linarith) (mul_self_nonneg _)) L.a0
  · change 0 < ⟪V 1, x 5 - x 3⟫
    obtain ⟨g0, -, -, e⟩ := vals126 R
    refine pos_of_mul_pos_right (a := N.i * N.b - N.d) ?_ (sub_pos.2 L.di).le
    rw [e]; exact mul_pos M g0
  · change 0 < ⟪V 4, x 5 - x 3⟫
    obtain ⟨g0, -, e⟩ := vals046 R
    refine pos_of_mul_pos_right (a := N.J) ?_ L.J0.le
    rw [e]; exact mul_pos (by linarith) g0

/-- **The apex edge at `2`**: `a < m` and `b (J + k - 1) ≤ c (a - 1 - m)`. -/
theorem NarrowB.apexEdgeAtTwo (R : N.Ring x U V) (L : N.Label) (am : N.a < N.m) (D : N.b * (N.J + N.k - 1) ≤ N.c * (N.a - 1 - N.m)) : Loc x := by
  let σ : Fin 7 → Fin 7 := ![3, 2, 1, 0, 4, 6, 5]
  have hσ : Function.Injective σ := by decide
  have j0 := sub_pos.2 L.J1
  obtain ⟨P, hP⟩ : ∃ P, (1 - N.J) * P = N.k + N.c * N.s1 := ⟨_, mul_div_cancel₀ _ j0.ne'⟩
  have bound := NarrowB.apex_bound L.J1 L.c0 L.k0 L.R1 L.b0 am D hP
  have g3 : ⟪U 3, x 6 - x 3⟫ < 0 := by simpa using face_lt R.a3 6 3
  have p3 : ⟪U 3, x 5 - x 3⟫ = 0 := by simpa using face_eq R.a3 5 3
  have e3 : ⟪U 3, x 4 - x 3⟫ = 0 := by simpa using face_eq R.a3 4 3
  refine Loc.of_comp hσ (bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert (fun i => x (σ i)) ![V 2, V 1, 0, 0, 0] ![U 2, U 1, U 0, 0, U 3]
    (rename R.b2 σ (by decide)) (rename R.b1 σ (by decide)) (rename R.a2 σ (by decide)) (rename R.a1 σ (by decide)) (rename R.a0 σ (by decide))
    (rename R.a3 σ (by decide)) ?_ ?_ ?_)
  · change 0 ≤ det3 (x 6 - x 3) (x 5 - x 3) (x 2 - x 3) * det3 (x 6 - x 3) (x 5 - x 3) (x 1 - x 3)
    have key : ∀ {C B p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → B = N.i • p - N.d • e + N.f • g →
        N.a * (det3 g p C * det3 g p B) = N.b * N.d * (det3 p e g * det3 p e g) := fun {C B p e g} h hB => by
      have hC : C = N.a⁻¹ • (p - N.b • e + N.m • g) := by
        have := L.a0.ne'
        rw [h]; match_scalars <;> field_simp <;> ring
      have := L.a0.ne'
      clear h; subst hC hB
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
    refine nonneg_of_mul_nonneg_right (a := N.a) ((key R.hm R.hB) ▸ mul_nonneg (mul_pos L.b0 L.d0).le (mul_self_nonneg _)) L.a0
  · change 0 < ⟪U 0, x 6 - x 2⟫
    obtain ⟨g0, e1, -⟩ := vals015 R L
    have hp : ⟪U 0, x 5 - x 3⟫ = P * ⟪U 0, x 6 - x 3⟫ := by
      refine mul_left_cancel₀ j0.ne' ?_
      have h := (face015_of R L).p
      linear_combination h - ⟪U 0, x 6 - x 3⟫ * hP
    have e := (R.ev (U 0)).1
    rw [hp, e1] at e
    rw [← sub_sub_sub_cancel_right (x 6) (x 2) (x 3), inner_sub_right]
    refine pos_of_mul_pos_right (a := N.a) ?_ L.a0.le
    have h := mul_pos (show 0 < N.a + N.b * N.s1 - (P + N.m) by linarith) g0
    linear_combination h - e
  · change 0 < ⟪U 3, x 6 - x 2⟫
    have e := (R.ev (U 3)).1
    rw [p3, e3] at e
    rw [← sub_sub_sub_cancel_right (x 6) (x 2) (x 3), inner_sub_right]
    refine pos_of_mul_pos_right (a := N.a) ?_ L.a0.le
    have h := mul_pos (sub_pos.2 am) (neg_pos.2 g3)
    linear_combination h - e

/-- **Views from neighbors to the apices**: `M = 0`, `a < m`, `a d ≤ b`. -/
theorem NarrowB.neighbors (R : N.Ring x U V) (L : N.Label) (nar : N.m < N.a - 1 + N.b) (ck : N.c + N.k < 1)
    (M : N.b * (1 - N.f) + N.d * (N.m - N.a) = 0) (am : N.a < N.m) (ad : N.a * N.d ≤ N.b) : Loc x := by
  let σ : Fin 7 → Fin 7 := ![3, 2, 1, 0, 4, 5, 6]
  have hσ : Function.Injective σ := by decide
  have g3 : ⟪U 3, x 6 - x 3⟫ < 0 := by simpa using face_lt R.a3 6 3
  have p3 : ⟪U 3, x 5 - x 3⟫ = 0 := by simpa using face_eq R.a3 5 3
  have e3 : ⟪U 3, x 4 - x 3⟫ = 0 := by simpa using face_eq R.a3 4 3
  refine Loc.of_comp hσ (bipyramidWithViewsFromNeighborsToTheApexesIsLocallyRupert (fun i => x (σ i)) ![U 2, U 1, U 0, U 4, U 3] ![V 2, V 1, V 0, V 4, V 3]
    (rename R.a2 σ (by decide)) (rename R.a1 σ (by decide)) (rename R.a0 σ (by decide)) (rename R.a4 σ (by decide)) (rename R.a3 σ (by decide))
    (rename R.b2 σ (by decide)) (rename R.b1 σ (by decide)) (rename R.b0 σ (by decide)) (rename R.b4 σ (by decide)) (rename R.b3 σ (by decide))
    ?_ ?_ ?_ ?_ (.inr (.inr ?_)))
  · change 0 ≤ det3 (x 5 - x 2) (x 6 - x 2) (x 3 - x 2) * det3 (x 5 - x 2) (x 6 - x 2) (x 4 - x 2)
    have key : ∀ {C p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g →
        N.a ^ 2 * (det3 (p - C) (g - C) (0 - C) * det3 (p - C) (g - C) (e - C)) = N.b * (N.a - 1 + N.b - N.m) * (det3 p e g * det3 p e g) := fun {C p e g} h => by
      have hC : C = N.a⁻¹ • (p - N.b • e + N.m • g) := by
        have := L.a0.ne'
        rw [h]; match_scalars <;> field_simp <;> ring
      have := L.a0.ne'
      clear h; subst hC
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; field_simp; ring
    have h := key R.hm
    simp only [sub_sub_sub_cancel_right, zero_sub, neg_sub] at h
    have a0 := L.a0
    refine nonneg_of_mul_nonneg_right (a := N.a ^ 2) (h ▸ mul_nonneg (mul_nonneg L.b0.le (by linarith)) (mul_self_nonneg _)) (by positivity)
  · change 0 ≤ ⟪V 1, x 5 - x 3⟫
    obtain ⟨-, -, -, e⟩ := vals126 R
    rw [M, zero_mul] at e
    exact ((mul_eq_zero.1 e).resolve_left (sub_pos.2 L.di).ne').ge
  · change 0 ≤ ⟪V 4, x 5 - x 3⟫
    obtain ⟨g0, -, e⟩ := vals046 R
    refine nonneg_of_mul_nonneg_right (a := N.J) ?_ L.J0
    rw [e]; exact mul_nonneg (by linarith) g0.le
  · change 0 < ⟪U 3, x 6 - x 2⟫
    have e := (R.ev (U 3)).1
    rw [p3, e3] at e
    rw [← sub_sub_sub_cancel_right (x 6) (x 2) (x 3), inner_sub_right]
    refine pos_of_mul_pos_right (a := N.a) ?_ L.a0.le
    have h := mul_pos (sub_pos.2 am) (neg_pos.2 g3)
    linear_combination h - e
  · change det3 (x 1 - x 2) (x 0 - x 1) (x 6 - x 2) * det3 (x 1 - x 2) (x 0 - x 1) (x 5 - x 3) ≤ 0
    have b0 := L.b0
    have split : x 1 - x 2 = ((N.b - N.a * N.d) / N.b) • (x 6 - x 2) + ((N.i * N.b - N.d) / N.b) • (x 5 - x 3) := by
      have key : ∀ {C B p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → B = N.i • p - N.d • e + N.f • g →
          B - C = ((N.b - N.a * N.d) / N.b) • (g - C) + ((N.i * N.b - N.d) / N.b) • p := fun {C B p e g} h hB => by
        have a0 := L.a0.ne'
        have b0' := b0.ne'
        have hC : C = N.a⁻¹ • (p - N.b • e + N.m • g) := by
          rw [h]; match_scalars <;> field_simp <;> ring
        have hf : N.f = 1 + N.d * (N.m - N.a) / N.b := by field_simp; linarith
        clear h; subst hC hB
        rw [hf]; match_scalars <;> field_simp <;> ring
      have h := key R.hm R.hB
      simpa only [sub_sub_sub_cancel_right] using h
    have id : ∀ (α β : ℝ) (u w B : ℝ³), det3 (α • u + β • w) B u * det3 (α • u + β • w) B w = -(α * β * det3 w B u ^ 2) := fun α β u w B => by
      simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [split, id]
    exact neg_nonpos.2 (mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.2 ad) b0.le) (div_nonneg (sub_pos.2 L.di).le b0.le)) (sq_nonneg _))

/-- **An outline next to the apex edge `35`**: `M < 0`, `a < m` and `c (a - 1 - m) < b (J + k - 1)`. -/
theorem NarrowB.outline (R : N.Ring x U V) (L : N.Label) (A : N.AltB) (mb : N.m < N.b) (ck : N.c + N.k < 1) (H0 : 0 < N.H)
    (a1 : 1 < N.a) (K : N.K ≤ 0) (M : N.b * (1 - N.f) + N.d * (N.m - N.a) < 0) (am : N.a < N.m)
    (D : N.c * (N.a - 1 - N.m) < N.b * (N.J + N.k - 1)) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have d0 := L.d0
  have c0 := L.c0
  have k0 := L.k0
  have J0 := L.J0
  have i0 := L.i0
  have j0 := sub_pos.2 L.J1
  have W0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  have E0 : 0 < N.i * N.b - N.d := sub_pos.2 L.di
  have S0 : 0 < N.H + N.m - N.b * N.s0 := by
    have h : N.J * (N.b - N.m) ≤ N.J * N.H - N.c * (1 - N.s0) := by linarith [A.2.1, L.e1]
    have s01 := s0_lt_one_of_faces R L
    have h' : N.b - N.m ≤ N.H := le_of_mul_le_mul_left (a := N.J) (by linarith [mul_pos c0 (sub_pos.2 s01)]) J0
    have := mul_lt_of_lt_one_right b0 s01
    linarith
  -- the parameters in the new numbering
  set a' := N.b / (N.b * N.f - N.d * N.m) with ha'
  set D' := (N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) / (N.b * N.f - N.d * N.m) with hb'
  set m' := (N.i * N.b - N.d) / (N.b * N.f - N.d * N.m) with hm'
  have a'1 : 1 < a' := by
    rw [ha', lt_div_iff₀ W0, one_mul]
    have e : N.b * (1 - N.f) + N.d * N.m = (N.i * N.b - N.d) * N.H + N.d * (N.H + N.m - N.b * N.s0) := by
      linear_combination -N.b * L.e2
    linarith [mul_pos E0 H0, mul_pos d0 S0]
  have m'0 : 0 < m' := div_pos E0 W0
  have mb' : m' < D' := by
    rw [hm', hb']; exact div_lt_div_of_pos_right (by linarith) W0
  -- `q = b k + c m`, `E = b (J + k - 1) - c (a - 1 - m)`
  have E' : 0 < N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m) := sub_pos.2 D
  have T0 : 0 < N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a)) := by linarith
  have G0 : 0 < N.b * (1 - N.k) + N.c * (N.a - N.m) := by
    have h1 := mul_lt_mul_of_pos_left (show N.c < 1 - N.k by linarith) b0
    have h2 := mul_pos c0 (show 0 < N.b - N.m by linarith)
    have h3 := mul_pos c0 a0
    linarith
  have cond1 : N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m) <
      D' * (N.b * N.k + N.c * N.m) * ((N.b * N.f - N.d * N.m) / (N.b * N.f - N.d * N.m)) := by
    rw [div_self W0.ne', mul_one, hb', div_mul_eq_mul_div, lt_div_iff₀ W0]
    have EW : N.b * N.f - N.d * N.m ≤ N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a)) := by
      unfold Nums.K at K; linarith
    have Eq : N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m) < N.b * N.k + N.c * N.m := by
      linarith [mul_pos b0 j0, mul_pos c0 (sub_pos.2 a1)]
    calc _ < (N.b * N.k + N.c * N.m) * (N.b * N.f - N.d * N.m) := mul_lt_mul_of_pos_right Eq W0
      _ ≤ (N.b * N.k + N.c * N.m) * (N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) :=
        mul_le_mul_of_nonneg_left EW (add_pos (mul_pos b0 k0) (mul_pos c0 m0)).le
      _ = _ := by ring
  rw [div_self W0.ne', mul_one] at cond1
  let σ : Fin 7 → Fin 7 := ![4, 0, 1, 2, 3, 6, 5]
  have hσ : Function.Injective σ := by decide
  have ne : ∀ {C p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → N.a * det3 (g - C) (0 - C) (p - C) = -N.b * det3 p e g := fun {C p e g} h => by
    have hC : C = N.a⁻¹ • (p - N.b • e + N.m • g) := by
      have := a0.ne'
      rw [h]; match_scalars <;> field_simp <;> ring
    have := a0.ne'
    clear h; subst hC
    simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; field_simp; ring
  have coords : ∀ {C A B p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → A = N.J • p + N.c • e + N.k • g → B = N.i • p - N.d • e + N.f • g →
      g - C = a' • (B - C) + D' • (0 - C) - m' • (p - C) ∧
      e - C = (N.m / N.b) • (g - C) + ((N.a + N.b - N.m - 1) / N.b) • (0 - C) + (1 / N.b) • (p - C) ∧
      A - C = ((N.b * N.k + N.c * N.m) / N.b) • (g - C) - ((N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) / N.b) • (0 - C) +
        ((N.b * N.J + N.c) / N.b) • (p - C) := fun {C A B p e g} h hA hB => by
    have a0' := a0.ne'
    have b0' := b0.ne'
    have W0' := W0.ne'
    have W1' : -(N.m * N.d) + N.b * N.f ≠ 0 := fun h => W0' (by linear_combination h)
    have hC : C = N.a⁻¹ • (p - N.b • e + N.m • g) := by
      rw [h]; match_scalars <;> field_simp <;> ring
    clear h; subst hC hA hB
    rw [ha', hb', hm']
    refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> field_simp <;> ring_nf
    field_simp; ring
  have c := coords R.hm R.hA R.hB
  have n := ne R.hm
  simp only [sub_sub_sub_cancel_right, zero_sub, neg_sub] at c n
  refine Loc.of_comp hσ (bipyramidWithAnOutlineNextToTheApexEdge35IsLocallyRupert (fun i => x (σ i)) a' D' m'
    ((N.b * N.k + N.c * N.m) / N.b) ((N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) / N.b) ((N.b * N.J + N.c) / N.b)
    (N.m / N.b) ((N.a + N.b - N.m - 1) / N.b) (1 / N.b) c.1 c.2.1 c.2.2 ?_ a'1 (div_pos m0 b0) (div_pos (by linarith) b0)
    (div_pos E' b0) (one_div_pos.2 b0) m'0 mb' ?_ ?_ ?_ ?_ ?_ ?_)
  · change det3 (x 6 - x 2) (x 3 - x 2) (x 5 - x 2) ≠ 0
    intro h
    rw [h, mul_zero] at n
    exact mul_ne_zero (neg_ne_zero.2 b0.ne') R.pos.2.2.2.2.2.2.2 n.symm
  · rw [← add_div, div_lt_one b0]; linarith
  · rw [div_lt_iff₀ b0, show D' * ((N.b * N.k + N.c * N.m) / N.b) * N.b = D' * (N.b * N.k + N.c * N.m) by field_simp]
    exact cond1
  · rw [show (N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) / N.b * m' =
        (N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) * m' / N.b by ring,
      show D' * ((N.b * N.J + N.c) / N.b) = D' * (N.b * N.J + N.c) / N.b by ring]
    refine div_lt_div_of_pos_right ?_ b0
    rw [hm', hb', ← mul_div_assoc, div_mul_eq_mul_div]
    refine div_lt_div_of_pos_right ?_ W0
    have h1 := mul_pos T0 G0
    have h2 : 0 < (N.b * (1 - N.f) + N.d * (N.m - N.a)) * -(N.b * N.J + N.c) :=
      mul_pos_of_neg_of_neg M (neg_neg_of_pos (add_pos (mul_pos b0 J0) c0))
    have h3 := mul_pos E0 G0
    have e : (N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) * (N.b * N.J + N.c) -
        (N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) * (N.i * N.b - N.d) =
        (N.i * N.b - N.d) * (N.b * (1 - N.k) + N.c * (N.a - N.m)) - (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (N.b * N.J + N.c) := by ring
    linarith
  · have e : N.m / N.b * m' - D' * (1 - N.m / N.b - 1 / N.b) =
        (N.m * (N.i * N.b - N.d) - (N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) * (N.b - N.m - 1)) /
          (N.b * (N.b * N.f - N.d * N.m)) := by
      rw [hm', hb']
      have := b0.ne'
      have := W0.ne'
      field_simp
    have e' : (N.a + N.b - N.m - 1) / N.b * m' = (N.a + N.b - N.m - 1) * (N.i * N.b - N.d) / (N.b * (N.b * N.f - N.d * N.m)) := by
      rw [hm', div_mul_div_comm]
    rw [e', hb', div_mul_eq_mul_div, div_le_div_iff₀ W0 (mul_pos b0 W0)]
    refine le_of_eq_of_le (b := (N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) * (1 - N.m / N.b - 1 / N.b) *
      (N.b * (N.b * N.f - N.d * N.m))) rfl ?_
    have e2 : (N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) * (1 - N.m / N.b - 1 / N.b) * (N.b * (N.b * N.f - N.d * N.m)) =
        ((N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) * (N.b - N.m - 1)) * (N.b * N.f - N.d * N.m) := by
      have := b0.ne'
      field_simp
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ W0.le
    have bm : N.b ≤ N.m + 1 := by
      have Ak : 1 - N.J - N.c < N.k := by linarith [mul_lt_of_lt_one_right c0 L.s11, L.R1]
      have h := mul_le_mul_of_nonneg_left Ak.le m0.le
      have h' : 0 ≤ (1 - N.b + N.m) * N.k := by linarith [A.1]
      have := nonneg_of_mul_nonneg_left h' k0
      linarith
    have h1 := mul_nonneg (neg_pos.2 M).le (show 0 ≤ N.m + 1 - N.b by linarith)
    have h2 := mul_pos a0 E0
    linarith
  · have h1 : 0 < N.a * N.d + -(N.a * N.d) + N.a * (N.i * N.b - N.d) := by linarith [mul_pos a0 E0]
    have e1 : (1 - N.m / N.b) * (D' * ((N.b * N.J + N.c) / N.b) - (N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) / N.b * m') =
        (N.b - N.m) * ((N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) * (N.b * N.J + N.c) -
          (N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) * (N.i * N.b - N.d)) / (N.b ^ 2 * (N.b * N.f - N.d * N.m)) := by
      rw [hm', hb']
      have := b0.ne'
      have := W0.ne'
      field_simp
    have e2 : (1 - (N.b * N.k + N.c * N.m) / N.b) * (D' * (1 / N.b) + (N.a + N.b - N.m - 1) / N.b * m') =
        (N.b - N.b * N.k - N.c * N.m) * ((N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) +
          (N.a + N.b - N.m - 1) * (N.i * N.b - N.d)) / (N.b ^ 2 * (N.b * N.f - N.d * N.m)) := by
      rw [hm', hb']
      have := b0.ne'
      have := W0.ne'
      field_simp
      ring
    rw [e1, e2]
    refine div_lt_div_of_pos_right ?_ (mul_pos (pow_pos b0 2) W0)
    have I0 : 0 < 1 - N.c - N.k := by linarith
    have p1 := mul_pos (mul_pos (mul_pos b0 J0) E0) (mul_pos a0 I0)
    have p2 := mul_nonneg (mul_nonneg b0.le (neg_pos.2 M).le) (show 0 ≤ 1 - N.c - N.k + N.J * (N.m - N.b) from A.2.1)
    have e : (N.b - N.b * N.k - N.c * N.m) * ((N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) +
          (N.a + N.b - N.m - 1) * (N.i * N.b - N.d)) -
        (N.b - N.m) * ((N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) * (N.b * N.J + N.c) -
          (N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) * (N.i * N.b - N.d)) =
        N.b * N.a * (N.i * N.b - N.d) * (1 - N.c - N.k) +
          N.b * -(N.b * (1 - N.f) + N.d * (N.m - N.a)) * (1 - N.c - N.k + N.J * (N.m - N.b)) := by ring
    have p3 : 0 < N.b * N.a * (N.i * N.b - N.d) * (1 - N.c - N.k) := mul_pos (mul_pos (mul_pos b0 a0) E0) I0
    linarith
  · have e1 : (N.b * N.k + N.c * N.m) / N.b * (D' - D' * (1 / N.b) - (N.a + N.b - N.m - 1) / N.b * m') =
        (N.b * N.k + N.c * N.m) * ((N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) * (N.b - 1) -
          (N.a + N.b - N.m - 1) * (N.i * N.b - N.d)) / (N.b ^ 2 * (N.b * N.f - N.d * N.m)) := by
      rw [hm', hb']
      have := b0.ne'
      have := W0.ne'
      field_simp
    have e2 : N.m / N.b * (D' - D' * ((N.b * N.J + N.c) / N.b) + (N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) / N.b * m') =
        N.m * ((N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) * (N.b - (N.b * N.J + N.c)) +
          (N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) * (N.i * N.b - N.d)) / (N.b ^ 2 * (N.b * N.f - N.d * N.m)) := by
      rw [hm', hb']
      have := b0.ne'
      have := W0.ne'
      field_simp
    rw [e1, e2]
    refine div_lt_div_of_pos_right ?_ (mul_pos (pow_pos b0 2) W0)
    have p1 : 0 < N.a * N.b * N.k * (N.i * N.b - N.d) := mul_pos (mul_pos (mul_pos a0 b0) k0) E0
    have p2 := mul_nonneg (mul_nonneg b0.le (neg_pos.2 M).le) (show 0 ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c) from A.1)
    have e : N.m * ((N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) * (N.b - (N.b * N.J + N.c)) +
          (N.b * (N.J + N.k - 1) - N.c * (N.a - 1 - N.m)) * (N.i * N.b - N.d)) -
        (N.b * N.k + N.c * N.m) * ((N.i * N.b - N.d - (N.b * (1 - N.f) + N.d * (N.m - N.a))) * (N.b - 1) -
          (N.a + N.b - N.m - 1) * (N.i * N.b - N.d)) =
        N.a * N.b * N.k * (N.i * N.b - N.d) +
          N.b * -(N.b * (1 - N.f) + N.d * (N.m - N.a)) * ((1 - N.b) * N.k + N.m * (1 - N.J - N.c)) := by ring
    linarith

/-- **The ring and the quadrilateral** `4 5 1 6`, with `F v ≤ 1`. -/
theorem NarrowB.ringQuad (R : N.Ring x U V) (L : N.Label) (K : N.b * (1 - N.i) ≤ N.d * (N.a - 1))
    (v : 1 - N.f < N.i * (N.a - N.m)) (e : N.i + N.f < 1 + N.d) (side : (1 - N.i) * (1 - N.c - N.k) < N.J * (N.f - N.d))
    (Fv : (N.J + N.c - 1) * (N.a * N.i + N.f - N.i * N.m - 1) ≤ N.k * (N.i * N.b - N.d)) : Loc x := by
  have S : Sol x U V := ⟨fun i => by
      fin_cases i
      exacts [rename R.a0 id (by decide), rename R.a1 id (by decide), rename R.a2 id (by decide), rename R.a3 id (by decide),
        rename R.a4 id (by decide)], fun i => by
      fin_cases i
      exacts [rename R.b0 id (by decide), rename R.b1 id (by decide), rename R.b2 id (by decide), rename R.b3 id (by decide),
        rename R.b4 id (by decide)]⟩
  obtain ⟨σ, F⟩ := bipyramidFaces_of S
  have J0 := L.J0
  have c0 := L.c0
  have d0 := L.d0
  have i0 := L.i0
  have D1 : 0 < N.c * (1 - N.i) + N.d * (1 - N.J) := add_pos (mul_pos c0 (sub_pos.2 L.i1)) (mul_pos d0 (sub_pos.2 L.J1))
  have Q : 0 < N.J * N.d + N.c * N.i := add_pos (mul_pos J0 d0) (mul_pos c0 i0)
  have e0 : N.s0 * (N.J * N.d + N.c * N.i) = N.i * (1 - N.k) - N.J * (1 - N.f) := by linear_combination N.i * L.e1 - N.J * L.e2
  refine bipyramidWithTheRingAndAQuadrilateralIsLocallyRupert x σ N.a N.b N.m N.i N.d N.f N.J N.c N.k R.hm R.hA R.hB R.pos.2.2.2.2.2.2.2 F
    L.a0 L.b0 L.i0 L.d0 L.f0 J0 c0 L.k0 L.i1 L.J1 ?_ ?_ K (by linarith) side (by linarith) (by linarith)
  · linarith [L.es, mul_pos L.s10 D1]
  · rw [← L.es, ← e0]
    have := mul_lt_mul_of_pos_right L.s01 (mul_pos D1 Q)
    linarith

/-- **The early wall** at the tie `m = a`, `f = 1`, with `i ≤ d`. -/
theorem NarrowB.earlyWall (R : N.Ring x U V) (L : N.Label) (A : N.AltB) (mb : N.m < N.b) (ck : N.c + N.k < 1) (a1 : 1 < N.a)
    (K : N.b * (1 - N.i) ≤ N.d * (N.a - 1)) (ma : N.m = N.a) (f1 : N.f = 1) (id : N.i ≤ N.d) (z0 : N.m < N.b * N.s0) : Loc x := by
  have b0 := L.b0
  have s01 := s0_lt_one_of_faces R L
  have H1 := L.H1
  have H0 := apexHeight_pos L.J0 L.c0 s01 L.e1 ck
  have b1 : 1 < N.b := by
    have := id.trans_lt L.di
    exact lt_of_mul_lt_mul_left (a := N.i) (by linarith) L.i0.le
  have t := NarrowB.tie_ineqs b1 L.c0 L.k0 L.i0 L.iJ L.J1 id L.e1 (by linarith [L.e2]) (f1 ▸ L.es) s01 H1 L.R1 L.s11 L.mb mb
    (ma ▸ K) (ma ▸ a1) z0 A.1 (by linarith [A.2.1])
  obtain ⟨t1, t2, t3, t4⟩ := t
  have W0 : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  have Km : N.K * N.m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by unfold Nums.K; linarith) L.m0.le
  set ρ : ℝ := (N.a - 1 - N.K * N.m / (N.b * N.f - N.d * N.m)) / N.b with hρ
  have bρ : N.b * ρ = N.a - 1 - N.K * N.m / (N.b * N.f - N.d * N.m) := by rw [hρ]; field_simp
  have q : N.K * N.m / (N.b * N.f - N.d * N.m) ≤ 0 := div_nonpos_of_nonpos_of_nonneg Km W0.le
  have ρ0 : 0 ≤ ρ := nonneg_of_mul_nonneg_right (a := N.b) (by linarith) b0
  have bZ : N.b * (N.s0 - N.H / N.b) = N.b * N.s0 - N.H := by field_simp
  have bX : N.b * (1 / N.b) = 1 := by field_simp
  have Z0 : 0 < N.s0 - N.H / N.b := by
    refine pos_of_mul_pos_right (a := N.b) ?_ b0.le
    rw [bZ]; linarith
  refine J_behind' R L H0 z0 (ρ := ρ) (X := 1 / N.b) (Z := N.s0 - N.H / N.b) ρ0 (.inr ⟨by linarith, ?_, ?_⟩)
    Z0 (bZ ▸ t1) bX.le ?_ ?_ (le_of_eq (by ring)) (bZ ▸ t4)
  · refine le_of_eq ?_
    rw [bρ, sub_sub_cancel, mul_div_cancel₀ _ W0.ne']
  · rw [f1, ma]; simp
  · refine le_of_mul_le_mul_left ?_ b0
    have e : N.b * (N.k * (1 / N.b) + (1 - N.J - N.c) * (N.s0 - N.H / N.b)) = N.k + (1 - N.J - N.c) * (N.b * N.s0 - N.H) := by
      field_simp
    rw [e]; linarith
  · refine le_of_mul_le_mul_left ?_ b0
    have e : N.b * ((1 - N.c - N.k) * (1 / N.b) + N.J * (N.s0 - N.H / N.b)) = 1 - N.c - N.k + N.J * (N.b * N.s0 - N.H) := by
      field_simp
    rw [e]; linarith

/-- **Parallel faces** at the tie `m = a`, `f = 1`, with `d < i`. -/
theorem NarrowB.parallel (R : N.Ring x U V) (L : N.Label) (mb : N.m < N.b) (a1 : 1 < N.a) (K : N.b * (1 - N.i) ≤ N.d * (N.a - 1))
    (ma : N.m = N.a) (f1 : N.f = 1) (di : N.d < N.i) : Loc x := by
  let σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 6, 5]
  have hσ : Function.Injective σ := by decide
  have a0 := L.a0
  have b0 := L.b0
  have ab : N.a < N.b := ma ▸ mb
  have ad : N.a * N.d < N.b := by
    have h := L.L0
    rw [f1, ma, mul_one] at h
    linarith
  have ia : 1 < N.i * N.a := by
    have h := K.trans_lt (mul_lt_mul_of_pos_right L.di (sub_pos.2 a1))
    have := lt_of_mul_lt_mul_left (a := N.b) (show N.b * (1 - N.i) < N.b * (N.i * (N.a - 1)) by linarith) b0.le
    linarith
  have last : N.k + N.J < 1 + N.k * N.i := by
    have h := mul_pos L.s10 (add_pos (mul_pos L.c0 (sub_pos.2 L.i1)) (mul_pos L.d0 (sub_pos.2 L.J1)))
    rw [L.es, f1] at h
    linarith
  have h2 : x 2 - x 3 = (x 6 - x 3) - (N.b / N.a) • (x 4 - x 3) + (1 / N.a) • (x 5 - x 3) := by
    have e := R.hm
    have a0' := a0.ne'
    rw [ma] at e
    rw [e]; match_scalars <;> field_simp <;> ring
  refine Loc.of_comp hσ (bipyramidWithParallelFacesIsLocallyRupert (fun i => x (σ i)) ![V 0, V 1, V 2, V 3, V 4] ![U 0, U 1, U 2, U 3, U 4]
    N.k N.c N.J N.d N.i (N.b / N.a) (1 / N.a)
    (rename R.b0 σ (by decide)) (rename R.b1 σ (by decide)) (rename R.b2 σ (by decide)) (rename R.b3 σ (by decide)) (rename R.b4 σ (by decide))
    (rename R.a0 σ (by decide)) (rename R.a1 σ (by decide)) (rename R.a2 σ (by decide)) (rename R.a3 σ (by decide)) (rename R.a4 σ (by decide))
    ?_ ?_ h2 L.c0 L.d0 ?_ di ?_ ?_ last)
  · change x 0 - x 3 = N.k • (x 6 - x 3) + N.c • (x 4 - x 3) + N.J • (x 5 - x 3)
    rw [R.hA]; module
  · change x 1 - x 3 = (x 6 - x 3) - N.d • (x 4 - x 3) + N.i • (x 5 - x 3)
    rw [R.hB, f1]; module
  · rw [lt_div_iff₀ a0]; linarith
  · exact div_lt_div_of_pos_right (by linarith) a0
  · rw [div_lt_iff₀ a0]; exact ia

/-! ## The tree -/

/-- **The narrow vertex with `125` not visible.** -/
theorem altB_nonpos (R : N.Ring x U V) (L : N.Label) (A : N.AltB) (mb : N.m < N.b) (K : N.K ≤ 0) : Loc x := by
  have b0 := L.b0
  have s01 := s0_lt_one_of_faces R L
  have H1 := L.H1
  have ck := NarrowB.ck L A mb
  have H0 := apexHeight_pos L.J0 L.c0 s01 L.e1 ck
  have K' : N.b * (1 - N.i) ≤ N.d * (N.a - 1) := by unfold Nums.K at K; linarith
  have a1 := NarrowB.a_gt_one L K'
  rcases le_or_gt (N.b * N.s0) N.m with z | z0
  · exact NarrowB.visible R L mb ck z
  rcases lt_or_ge 0 (N.b * (1 - N.f) + N.d * (N.m - N.a)) with M | M
  · exact NarrowB.apexEdge R L A.2.2 ck M
  rcases le_or_gt (N.i * (N.a - N.m)) (1 - N.f) with v | v
  · obtain ⟨am, am'⟩ := NarrowB.m_ge_a b0 L.di v M
    rcases M.lt_or_eq with M | M
    · rcases le_or_gt (N.b * (N.J + N.k - 1)) (N.c * (N.a - 1 - N.m)) with D | D
      · exact NarrowB.apexEdgeAtTwo R L (am' M) D
      · exact NarrowB.outline R L A mb ck H0 a1 K M (am' M) D
    rcases am.lt_or_eq with am | am
    · refine NarrowB.neighbors R L A.2.2 ck M am ?_
      -- `b i H = d (b s0 - m + a)`
      have e : N.b * (N.i * N.H) = N.d * (N.b * N.s0 - N.m + N.a) := by linear_combination N.b * L.e2 + M
      have h1 := mul_pos L.d0 (sub_pos.2 z0)
      have h2 := mul_lt_of_lt_one_right (mul_pos b0 L.i0) H1
      have h3 := mul_lt_of_lt_one_right b0 L.i1
      linarith
    have f1 : N.f = 1 := by
      rw [am, sub_self, mul_zero, add_zero] at M
      have := (mul_eq_zero.1 M).resolve_left b0.ne'
      linarith
    rcases lt_or_ge N.d N.i with di | di
    · exact NarrowB.parallel R L mb a1 K' am.symm f1 di
    · exact NarrowB.earlyWall R L A mb ck a1 K' am.symm f1 di z0
  have u : (1 - N.i) * N.m < N.f * (N.a - 1) := by
    refine lt_of_mul_lt_mul_left (a := N.b) ?_ b0.le
    have h := mul_le_mul_of_nonneg_right K' L.m0.le
    have h' := mul_lt_mul_of_pos_right L.L0 (sub_pos.2 a1)
    linarith
  rcases le_or_gt (1 + N.d) (N.i + N.f) with e | e
  · exact J_ringEdge R L e u v
  rcases lt_or_ge 1 (N.J + N.c) with Jc | Jc
  · have b1 : N.b < 1 := by
      have h := mul_neg_of_pos_of_neg L.m0 (show 1 - N.J - N.c < 0 by linarith)
      have h' : 0 < (1 - N.b) * N.k := by linarith [A.1]
      linarith [pos_of_mul_pos_left h' L.k0.le]
    refine J_apexEdge45 R L b1 ?_
    have eq : N.i * (1 - N.H) - N.d * (1 - N.s0) = N.i + N.f - 1 - N.d := by linear_combination -L.e2
    have h1 : N.i * (1 - N.H) < N.d * (1 - N.s0) := by linarith
    have h2 := mul_lt_mul_of_pos_right L.di (sub_pos.2 s01)
    have h3 := lt_of_mul_lt_mul_left (a := N.i) (show N.i * (1 - N.H) < N.i * (N.b * (1 - N.s0)) by linarith) L.i0.le
    have h4 := mul_lt_of_lt_one_left (sub_pos.2 s01) b1
    linarith
  rcases lt_or_ge (N.c * N.m * N.H) (N.b * (1 - N.k) * (N.H + N.m - N.b * N.s0)) with W | W
  · exact J_shortEdge' R L e ck z0 W (.inl ⟨v, u⟩)
  have D1 : 0 < N.c * (1 - N.i) + N.d * (1 - N.J) := Label.den L
  have side := NarrowB.ring_side b0 L.c0 L.k0 L.i0 L.iJ L.J1 L.di L.e1 L.e2 L.es (L.s10.trans L.s01) s01 H0 H1 L.mb D1
    (by linarith [A.2.1]) z0 W
  refine NarrowB.ringQuad R L K' v e side ?_
  have h1 := mul_nonpos_of_nonpos_of_nonneg (show N.J + N.c - 1 ≤ 0 by linarith) (show 0 ≤ N.a * N.i + N.f - N.i * N.m - 1 by linarith)
  exact h1.trans (mul_pos L.k0 (by linarith [L.di])).le

/-- The same from `HasBipyramidNumbers`. -/
theorem bipyramid_locallyRupert_of_narrow_side {a b m i d f J c k H s0 s1 : ℝ} (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1)
    (mb : m < b) (X : 0 ≤ (1 - b) * k + m * (1 - J - c)) (Y : 0 ≤ 1 - c - k + J * (m - b)) (nar : m < a - 1 + b)
    (K : b * (1 - i) ≤ d * (a - 1)) : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j)) := by
  obtain ⟨U, V, R, L⟩ := exists_ring h
  exact altB_nonpos R L ⟨X, Y, nar⟩ mb (by unfold Nums.K; linarith)

end MinimalityExtra.PentagonalBipyramid
