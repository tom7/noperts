module

public import Mathlib

@[expose] public section

/-!
# Six failing segments under six caps force all six products

Three indices `a, b, k`.  The letters are
`p, q, z = c_a, c_b, c_k`, `x, w = x_ab, x_ak`, `l, v = x_ba, x_bk`, `j, y = x_ka, x_kb`,
`ra, rb, rk = r_a, r_b, r_k` and `A, B, K = D_a, D_b, D_k`.
-/

namespace MinimalityExtra.EndpointProducts

/-- The row equations, the lower bounds `x_ij > c_k`, the six caps and `G_i ≥ 0`. -/
structure CapSys (p q z x w l v j y ra rb rk A B K : ℝ) : Prop where
  hp : 0 < p
  hq : 0 < q
  hz : 0 < z
  sum : p + q + z = 1
  hra : 0 < ra
  hrb : 0 < rb
  hrk : 0 < rk
  hA : 0 < A
  hB : 0 < B
  hK : 0 < K
  row_a : x * rb + w * rk = 1
  row_b : l * ra + v * rk = 1
  row_k : j * ra + y * rb = 1
  hx : z < x
  hw : q < w
  hl : z < l
  hv : p < v
  hj : q < j
  hy : p < y
  cap_x : q * x * (A * B + B * K + K * A) ≤ A + K
  cap_y : q * y * (A * B + B * K + K * A) ≤ A + K
  cap_w : z * w * (A * B + B * K + K * A) ≤ A + B
  cap_v : z * v * (A * B + B * K + K * A) ≤ A + B
  cap_l : p * l * (A * B + B * K + K * A) ≤ B + K
  cap_j : p * j * (A * B + B * K + K * A) ≤ B + K
  Ga : 1 + p * A ≤ (1 - p) * (p * A) + (1 - q) * (q * B) + (1 - z) * (z * K)
  Gb : 1 + q * B ≤ (1 - p) * (p * A) + (1 - q) * (q * B) + (1 - z) * (z * K)
  Gk : 1 + z * K ≤ (1 - p) * (p * A) + (1 - q) * (q * B) + (1 - z) * (z * K)

/-- The endpoint value `s` of the segment obstructs: `0 < Δ ≤ δ (s - v K)` and `s < 1 / x`, where
`Δ = x B - (w - v) K` and `δ = (x + w) / (l + v) - 1 > 0`. -/
def EndBad (x w l v B K s : ℝ) : Prop :=
  0 < x * B - (w - v) * K ∧ l + v < x + w ∧
    (x * B - (w - v) * K) * (l + v) ≤ (x + w - l - v) * (s - v * K) ∧ s < 1 / x

/-- The endpoint exception at `r_b - r_k`. -/
def EPr (x w l v y rb rk B K : ℝ) : Prop :=
  EndBad x w l v B K (rb - rk) ∧ 1 / y - 1 / v ≤ rb - rk

/-- The endpoint exception at `1 / y - 1 / v`. -/
def EPy (x w l v y B K : ℝ) : Prop := EndBad x w l v B K (1 / y - 1 / v)

/-- The segment of the order `(a, b, k)` fails, with the exception split by its endpoint. -/
def Seg (x w l v y rb rk B K : ℝ) : Prop :=
  1 ≤ x * v * K ∨ y * v ≤ x * (v - y) ∨ x * B ≤ (w - v) * K ∨
    EPr x w l v y rb rk B K ∨ EPy x w l v y B K

/-- All six segments fail. -/
structure SixSeg (x w l v j y ra rb rk A B K : ℝ) : Prop where
  abk : Seg x w l v y rb rk B K
  kab : Seg j y w x l ra rb A B
  bka : Seg v l y j w rk ra K A
  akb : Seg w x j y v rk rb K B
  bak : Seg l v x w j ra rk A K
  kba : Seg y j v l x rb ra B A

variable {p q z x w l v j y ra rb rk A B K : ℝ}

theorem SixSeg.rot (h : SixSeg x w l v j y ra rb rk A B K) :
    SixSeg j y w x v l rk ra rb K A B :=
  ⟨h.kab, h.bka, h.abk, h.kba, h.akb, h.bak⟩

theorem SixSeg.swap (h : SixSeg x w l v j y ra rb rk A B K) :
    SixSeg w x j y l v ra rk rb A K B :=
  ⟨h.akb, h.bak, h.kba, h.abk, h.kab, h.bka⟩

namespace CapSys

theorem rot (s : CapSys p q z x w l v j y ra rb rk A B K) :
    CapSys z p q j y w x v l rk ra rb K A B where
  hp := s.hz
  hq := s.hp
  hz := s.hq
  sum := by linarith [s.sum]
  hra := s.hrk
  hrb := s.hra
  hrk := s.hrb
  hA := s.hK
  hB := s.hA
  hK := s.hB
  row_a := s.row_k
  row_b := by linarith [s.row_a]
  row_k := by linarith [s.row_b]
  hx := s.hj
  hw := s.hy
  hl := s.hw
  hv := s.hx
  hj := s.hv
  hy := s.hl
  cap_x := by linarith [s.cap_j]
  cap_y := by linarith [s.cap_l]
  cap_w := by linarith [s.cap_y]
  cap_v := by linarith [s.cap_x]
  cap_l := by linarith [s.cap_w]
  cap_j := by linarith [s.cap_v]
  Ga := by linarith [s.Gk]
  Gb := by linarith [s.Ga]
  Gk := by linarith [s.Gb]

theorem swap (s : CapSys p q z x w l v j y ra rb rk A B K) :
    CapSys p z q w x j y l v ra rk rb A K B where
  hp := s.hp
  hq := s.hz
  hz := s.hq
  sum := by linarith [s.sum]
  hra := s.hra
  hrb := s.hrk
  hrk := s.hrb
  hA := s.hA
  hB := s.hK
  hK := s.hB
  row_a := by linarith [s.row_a]
  row_b := s.row_k
  row_k := s.row_b
  hx := s.hw
  hw := s.hx
  hl := s.hj
  hv := s.hy
  hj := s.hl
  hy := s.hv
  cap_x := by linarith [s.cap_w]
  cap_y := by linarith [s.cap_v]
  cap_w := by linarith [s.cap_x]
  cap_v := by linarith [s.cap_y]
  cap_l := by linarith [s.cap_j]
  cap_j := by linarith [s.cap_l]
  Ga := by linarith [s.Ga]
  Gb := by linarith [s.Gk]
  Gk := by linarith [s.Gb]

theorem posx (s : CapSys p q z x w l v j y ra rb rk A B K) :
    0 < x ∧ 0 < w ∧ 0 < l ∧ 0 < v ∧ 0 < j ∧ 0 < y :=
  ⟨s.hz.trans s.hx, s.hq.trans s.hw, s.hz.trans s.hl, s.hp.trans s.hv, s.hq.trans s.hj,
    s.hp.trans s.hy⟩

/-- `(1 - c_a) d_a + c_a d_b ≥ 1`. -/
theorem pair_ab (s : CapSys p q z x w l v j y ra rb rk A B K) :
    1 ≤ (1 - p) * (p * A) + p * (q * B) := by
  have h1 := mul_le_mul_of_nonneg_left s.Gk (show 0 ≤ 1 - z by linarith [s.hp, s.hq, s.sum])
  have h2 := mul_le_mul_of_nonneg_left s.Gb s.hz.le
  have hs := s.sum
  clear s
  obtain rfl : q = 1 - p - z := by linarith
  linarith

/-- `h_a ≤ 1 - c_a`. -/
theorem ha_le (s : CapSys p q z x w l v j y ra rb rk A B K) :
    B + K ≤ p * (q + z) * (A * B + B * K + K * A) := by
  have h1 := mul_le_mul_of_nonneg_left s.pair_ab s.hK.le
  have h2 := mul_le_mul_of_nonneg_left s.swap.pair_ab s.hB.le
  have hs := s.sum
  clear s
  obtain rfl : p = 1 - q - z := by linarith
  linarith

theorem Qpos (s : CapSys p q z x w l v j y ra rb rk A B K) :
    0 < A * B + B * K + K * A := by
  have := mul_pos s.hA s.hB
  have := mul_pos s.hB s.hK
  have := mul_pos s.hK s.hA
  linarith

theorem l_le (s : CapSys p q z x w l v j y ra rb rk A B K) : l ≤ q + z := by
  have h := s.cap_l.trans s.ha_le
  have hQ := mul_pos s.hp s.Qpos
  refine le_of_mul_le_mul_right ?_ hQ
  linarith

theorem j_le (s : CapSys p q z x w l v j y ra rb rk A B K) : j ≤ q + z := by
  linarith [s.swap.l_le]

theorem w_le (s : CapSys p q z x w l v j y ra rb rk A B K) : w ≤ p + q := by
  linarith [s.rot.l_le]

theorem v_le (s : CapSys p q z x w l v j y ra rb rk A B K) : v ≤ p + q := by
  linarith [s.rot.j_le]

theorem y_le (s : CapSys p q z x w l v j y ra rb rk A B K) : y ≤ z + p := by
  linarith [s.rot.rot.l_le]

theorem x_le (s : CapSys p q z x w l v j y ra rb rk A B K) : x ≤ z + p := by
  linarith [s.rot.rot.j_le]

/-- The caps with the three weights `f + g + h = 1`, `f = λ / D_a` and so on. -/
theorem units (s : CapSys p q z x w l v j y ra rb rk A B K) :
    ∃ f g h : ℝ, 0 < f ∧ 0 < g ∧ 0 < h ∧ f + g + h = 1 ∧
      f * (A * B + B * K + K * A) = B * K ∧
      q * (x * B) ≤ 1 - g ∧ q * (y * B) ≤ 1 - g ∧ z * (w * K) ≤ 1 - h ∧
      p * (l * A) ≤ 1 - f ∧ p * (j * A) ≤ 1 - f := by
  have hQ := s.Qpos
  have hA := s.hA
  have hB := s.hB
  have hK := s.hK
  refine ⟨B * K / (A * B + B * K + K * A), K * A / (A * B + B * K + K * A),
    A * B / (A * B + B * K + K * A), by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hQ]
    linarith [mul_le_mul_of_nonneg_right s.cap_x hB.le]
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hQ]
    linarith [mul_le_mul_of_nonneg_right s.cap_y hB.le]
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hQ]
    linarith [mul_le_mul_of_nonneg_right s.cap_w hK.le]
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hQ]
    linarith [mul_le_mul_of_nonneg_right s.cap_l hA.le]
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hQ]
    linarith [mul_le_mul_of_nonneg_right s.cap_j hA.le]

/-- `(1 - c_a) / h_a ≥ 1 + t_a - c_a d_k`, at an entry `m ≤ h_a`. -/
theorem cap_strong (s : CapSys p q z x w l v j y ra rb rk A B K) {f m : ℝ} (hf : 0 < f)
    (hm : 0 < m) (hm1 : m ≤ q + z) (hmA : p * (m * A) ≤ 1 - f) :
    m * (1 + f - p * (z * K)) ≤ q + z := by
  have h1 := mul_le_mul_of_nonneg_left s.swap.pair_ab hm.le
  have h2 := mul_le_mul_of_nonneg_left hmA (show 0 ≤ q + z by linarith [s.hq, s.hz])
  have h3 := mul_le_mul_of_nonneg_right hm1 hf.le
  have hs := s.sum
  clear s
  obtain rfl : p = 1 - q - z := by linarith
  linarith

/-- The obstruction `F (a, b, k)` excludes the product `P (k, a, b)`. -/
theorem F_not_P (s : CapSys p q z x w l v j y ra rb rk A B K) (hF : x * B ≤ (w - v) * K) :
    ¬ 1 ≤ j * x * B := by
  intro hP
  obtain ⟨f, g, h, hf, hg, hh, hfgh, -, c1, -, c2, -, c3⟩ := s.units
  obtain ⟨-, -, -, -, hj, -⟩ := s.posx
  have a0 := s.cap_strong hf hj s.j_le c3
  have a1 := mul_le_mul_of_nonneg_left hF s.hz.le
  have a2 := mul_lt_mul_of_pos_right s.hv (mul_pos s.hz s.hK)
  have a3 : (q + z) * (x * B) < 1 + f - p * (z * K) := by linarith
  have a4 := mul_lt_mul_of_pos_left a3 hj
  have a5 := mul_le_mul_of_nonneg_left hP (show 0 ≤ q + z by linarith [s.hq, s.hz])
  linarith

theorem F_ratio (s : CapSys p q z x w l v j y ra rb rk A B K) (hF : x * B ≤ (w - v) * K) :
    z * B < q * K := by
  have h1 := mul_lt_mul_of_pos_right s.hx s.hB
  have h2 := mul_lt_mul_of_pos_right (show w - v < q by linarith [s.w_le, s.hv]) s.hK
  linarith

/-- On a directed cycle with only `P` and `F`, every order has `P`. -/
theorem cycle (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h1 : 1 ≤ x * v * K ∨ x * B ≤ (w - v) * K)
    (h2 : 1 ≤ j * x * B ∨ j * A ≤ (y - x) * B)
    (h3 : 1 ≤ v * j * A ∨ v * K ≤ (l - j) * A) : 1 ≤ x * v * K := by
  rcases h1 with h1 | h1
  · exact h1
  have h2' := h2.resolve_left (s.F_not_P h1)
  have h3' := h3.resolve_left (s.rot.F_not_P h2')
  have r1 := mul_lt_mul_of_pos_left (s.F_ratio h1) s.hp
  have r2 := mul_lt_mul_of_pos_left (s.rot.F_ratio h2') s.hz
  have r3 := mul_lt_mul_of_pos_left (s.rot.rot.F_ratio h3') s.hq
  linarith

end CapSys

/-! ### The reciprocal endpoint excludes the reverse product -/

theorem rec_core_large {Q Z Y K : ℝ} (hQ0 : 0 < Q) (hZ : 0 < Z) (hK : 0 < K)
    (hY : 1 - Q < Y) (hY1 : Y < 1) (h2 : 4 * Y ^ 2 * K < 1)
    (h3 : 4 * Y * Z ≤ (1 - Y) ^ 2) (h4 : Q ≤ Z * (Q * K + 1)) (hh : 1 / 2 ≤ Y) : False := by
  have a1 : 2 * Z ≤ 4 * Y * Z := by nlinarith
  have a2 : (1 - Y) ^ 2 ≤ 1 / 2 * Q := by nlinarith
  have a3 : (1 - Y) ^ 2 ≤ 1 / 4 := by nlinarith
  have a4 : K < 1 := by nlinarith [mul_nonneg hK.le (show 0 ≤ 4 * Y ^ 2 - 1 by nlinarith)]
  have a5 : Z * (Q * K) ≤ 1 / 8 * (Q * 1) := by
    apply mul_le_mul (by linarith) (by nlinarith) (by positivity) (by norm_num)
  linarith

/-- The linear bound in `K` at the far end of its range. -/
theorem rec_core_end {Q Z Y K : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) (hZ : 0 < Z) (hK : 0 < K)
    (hY0 : 0 < Y) (hY : 1 - Q < Y) (hY1 : Y < 1) (h2 : 4 * Y ^ 2 * K < 1)
    (h3 : 4 * Y * Z ≤ (1 - Y) ^ 2)
    (h5 : Q ^ 2 / Y + (1 - Q) * (Q + Z) * (K / (1 + Y * K)) ≤ Z / Q + Z * K)
    (hh : Y < 1 / 2) :
    4 * Y * Q ^ 3 * (4 * Y + 1) + 4 * Y * Q * (1 - Q) * (Q + Z)
      < Z * (4 * Y ^ 2 + Q) * (4 * Y + 1) := by
  have hYK := mul_pos hY0 hK
  have a1 : Z * Y < Q ^ 3 := by
    have : (1 - Y) ^ 2 < Q ^ 2 := by nlinarith
    nlinarith [mul_pos (pow_pos hQ0 2) (show 0 < Q - 1 / 4 by linarith)]
  have a2 : 4 * Y / (4 * Y + 1) * K ≤ K / (1 + Y * K) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have a3 := mul_le_mul_of_nonneg_left a2
    (show 0 ≤ (1 - Q) * (Q + Z) from mul_nonneg (by linarith) (by linarith))
  have a4 : Z / Q < Q ^ 2 / Y := by
    rw [div_lt_div_iff₀ hQ0 hY0]
    linarith
  set β := Z - (1 - Q) * (Q + Z) * (4 * Y / (4 * Y + 1)) with hβ
  have a5 : 0 < K * β := by
    rw [hβ]
    linarith
  have a6 : 0 < β := pos_of_mul_pos_right a5 hK.le
  have a7 := mul_lt_mul_of_pos_right h2 a6
  have a8 : 4 * Y ^ 2 * (Q ^ 2 / Y - Z / Q) < β := by
    have : Q ^ 2 / Y - Z / Q ≤ K * β := by
      rw [hβ]
      linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * Y ^ 2 by positivity)
    linarith
  have a9 := mul_lt_mul_of_pos_right a8 (show 0 < Q * (4 * Y + 1) by positivity)
  have e1 : 4 * Y ^ 2 * (Q ^ 2 / Y - Z / Q) * (Q * (4 * Y + 1))
      = (4 * Y * Q ^ 3 - 4 * Y ^ 2 * Z) * (4 * Y + 1) := by
    field_simp
  have e2 : β * (Q * (4 * Y + 1)) = Z * Q * (4 * Y + 1) - (1 - Q) * (Q + Z) * (4 * Y) * Q := by
    rw [hβ]
    field_simp
  rw [e1, e2] at a9
  linarith

theorem rec_core_Q {Q Z Y : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) (hZ : 0 < Z)
    (hY0 : 0 < Y) (hY : 1 - Q < Y) (hY1 : Y < 1) (h1 : Q * Z < Y)
    (h3 : 4 * Y * Z ≤ (1 - Y) ^ 2)
    (he : 4 * Y * Q ^ 3 * (4 * Y + 1) + 4 * Y * Q * (1 - Q) * (Q + Z)
      < Z * (4 * Y ^ 2 + Q) * (4 * Y + 1)) : Q < 73 / 100 := by
  have b0 : 0 ≤ 4 * Y * Q * (1 - Q) * (Q + Z) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  have b1 : 4 * Y * Q ^ 3 < Z * (4 * Y ^ 2 + Q) := by
    refine lt_of_mul_lt_mul_right ?_ (show 0 ≤ 4 * Y + 1 by linarith)
    linarith
  have b2 : Y * (4 * Q ^ 3) < Y * ((1 - Y) ^ 2 + 1) := by
    linarith [mul_le_mul_of_nonneg_left h3 hY0.le]
  have b3 := lt_of_mul_lt_mul_left b2 hY0.le
  have b4 : (1 - Y) ^ 2 < Q ^ 2 := by nlinarith
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (sq_nonneg Q) (sub_nonneg.2 hc), mul_nonneg hQ0.le (sub_nonneg.2 hc)]

theorem rec_core_small {Q Z Y : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 73 / 100)
    (hY0 : 0 < Y) (hY : 1 - Q < Y) (hh : Y < 1 / 2)
    (h3 : 4 * Y * Z ≤ (1 - Y) ^ 2)
    (he : 4 * Y * Q ^ 3 * (4 * Y + 1) + 4 * Y * Q * (1 - Q) * (Q + Z)
      < Z * (4 * Y ^ 2 + Q) * (4 * Y + 1)) : False := by
  have b4 : (1 - Y) ^ 2 < Q ^ 2 := by nlinarith
  have hT : 0 < 4 * Y ^ 2 * (4 * Y + 1) + Q + 4 * Y * Q ^ 2 := by positivity
  have c1 := mul_lt_mul_of_pos_right (h3.trans_lt b4) hT
  have c2 := mul_lt_mul_of_pos_left he (show 0 < 4 * Y by linarith)
  have c3 : Q ^ 2 * (16 * Y ^ 2 * Q * (4 * Y + 1) + 16 * Y ^ 2 * (1 - Q))
      < Q ^ 2 * (4 * Y ^ 2 * (4 * Y + 1) + Q + 4 * Y * Q ^ 2) := by linarith
  have c4 := lt_of_mul_lt_mul_left c3 (sq_nonneg Q)
  have hY' : 0 < Y - 27 / 100 := by linarith
  have d1 : 27 / 100 * Y ≤ Y ^ 2 := by nlinarith
  have d2 : 729 / 10000 * Y ≤ Y ^ 3 := by nlinarith
  have d3 := mul_le_mul_of_nonneg_right d2 (show 0 ≤ 4 * Q - 1 by linarith)
  have d4 : Y * Q ^ 2 ≤ Y * (73 / 100 * Q) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hY0.le
  have d5 := mul_pos hY' hQ0
  linarith

theorem rec_core {Q Z Y K : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) (hZ : 0 < Z) (hK : 0 < K)
    (hY : 1 - Q < Y) (hY1 : Y < 1) (h1 : Q * Z < Y) (h2 : 4 * Y ^ 2 * K < 1)
    (h3 : 4 * Y * Z ≤ (1 - Y) ^ 2) (h4 : Q ≤ Z * (Q * K + 1))
    (h5 : Q ^ 2 / Y + (1 - Q) * (Q + Z) * (K / (1 + Y * K)) ≤ Z / Q + Z * K) : False := by
  have hY0 : 0 < Y := by linarith
  rcases le_or_gt (1 / 2) Y with hh | hh
  · exact rec_core_large hQ0 hZ hK hY hY1 h2 h3 h4 hh
  · have he := rec_core_end hQ0 hQ1 hZ hK hY0 hY hY1 h2 h3 h5 hh
    exact rec_core_small hQ0 (rec_core_Q hQ0 hQ1 hZ hY0 hY hY1 h1 h3 he) hY0 hY hh h3 he

/-- The bound `z v² ≤ w (v - y) (w - v)` out of the reciprocal endpoint and the product. -/
theorem rec_bound {t : ℝ} (hz : 0 < z) (hxz : z < x) (hlz : z < l) (hw : 0 < w) (hv : 0 < v)
    (hy : 0 < y) (hB : 0 < B) (hK : 0 < K) (ht : t * (y * v) = v - y) (htK : v * K < t)
    (hE : (x * B - (w - v) * K) * (l + v) ≤ (x + w - l - v) * (t - v * K))
    (hP : 1 ≤ w * y * B) : v < w ∧ z * v ^ 2 ≤ w * (v - y) * (w - v) := by
  have hx : 0 < x := hz.trans hxz
  have hl : 0 < l := hz.trans hlz
  have hT : 0 < v * K := mul_pos hv hK
  have ht0 : 0 < t := hT.trans htK
  have hyt : y * t < 1 := by
    have : v * (y * t) < v * 1 := by linarith
    exact lt_of_mul_lt_mul_left this hv.le
  -- the short form `s x B ≤ e t` is impossible when `w ≤ l + v`
  have short : (l + v) * (x * B) ≤ (x + w - l - v) * t → ¬ w ≤ l + v := by
    intro h1 h2
    have i1 : (x + w - l - v) * t ≤ x * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
    have i2 : x * ((l + v) * B) ≤ x * t := by linarith
    have i3 := le_of_mul_le_mul_left i2 hx
    have i4 := mul_le_mul_of_nonneg_right h2 hB.le
    have i5 := mul_le_mul_of_nonneg_left (i4.trans i3) hy.le
    linarith
  -- the long form gives the claim
  have long : z * (v * B) ≤ (w - v) * t → v < w ∧ z * v ^ 2 ≤ w * (v - y) * (w - v) := by
    intro h1
    have i0 : 0 < (w - v) * t := lt_of_lt_of_le (by positivity) h1
    have i1 : 0 < w - v := pos_of_mul_pos_left i0 ht0.le
    refine ⟨by linarith, ?_⟩
    have i2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ w * y * v by positivity)
    have i3 := mul_le_mul_of_nonneg_left hP (show 0 ≤ z * v ^ 2 by positivity)
    have i4 : w * y * v * ((w - v) * t) = w * (w - v) * (v - y) := by
      rw [← ht]
      ring
    linarith
  have hE' : v * ((l + v) * (x * B))
      ≤ (w - v) * (l + v) * (v * K) + (x + w - l - v) * v * (t - v * K) := by
    linarith [mul_le_mul_of_nonneg_left hE hv.le]
  have hd : 0 ≤ t - v * K := by linarith
  rcases le_or_gt ((x + w - l - v) * v) ((w - v) * (l + v)) with hc | hc
  · apply long
    have i1 := mul_le_mul_of_nonneg_right hc hd
    have i2 : (l + v) * (v * (x * B)) ≤ (l + v) * ((w - v) * t) := by linarith
    have i3 := le_of_mul_le_mul_left i2 (by linarith)
    have i4 := mul_le_mul_of_nonneg_right hxz.le (mul_pos hv hB).le
    linarith
  · have i1 := mul_le_mul_of_nonneg_right hc.le hT.le
    have i2 : v * ((l + v) * (x * B)) ≤ v * ((x + w - l - v) * t) := by linarith
    have i3 := le_of_mul_le_mul_left i2 hv
    have i4 : l + v < w := not_le.1 (short i3)
    apply long
    have i5 : z * ((x + w - l - v) * v) ≤ x * ((w - v) * (l + v)) := by
      have j1 := mul_le_mul_of_nonneg_left hlz.le (mul_pos hx hv).le
      have j2 := mul_le_mul_of_nonneg_left hxz.le
        (mul_nonneg (show 0 ≤ w - l - v by linarith) hv.le)
      have j3 : 0 ≤ x * (l * l) := by positivity
      have j4 : 0 ≤ x * ((w - l - v) * l) :=
        mul_nonneg hx.le (mul_nonneg (by linarith) hl.le)
      linarith
    have i6 := mul_le_mul_of_nonneg_right i5 ht0.le
    have i7 := mul_le_mul_of_nonneg_left i2 hz.le
    have i8 : (x * (l + v)) * (z * (v * B)) ≤ (x * (l + v)) * ((w - v) * t) := by linarith
    exact le_of_mul_le_mul_left i8 (by positivity)

namespace CapSys

/-- The last inequality for `rec_core`, before the scaling by `1 - c_k`. -/
theorem rec_last (s : CapSys p q z x w l v j y ra rb rk A B K) (hU : 1 ≤ (p + q) * y * B) :
    q ^ 2 / ((p + q) * y) + p * (q + z) * (K / (1 + (p + q) * y * K))
      ≤ z / q + z * ((p + q) * K) := by
  obtain ⟨-, -, -, -, hj, hy⟩ := s.posx
  have hp := s.hp
  have hq := s.hq
  have hz := s.hz
  have hB := s.hB
  have hK := s.hK
  have hBK : 0 < B + K := by linarith
  have a1 : p * A ≤ 1 / q - p * (B * K / (B + K)) := by
    have i1 := mul_le_mul_of_nonneg_right s.hj.le (mul_pos hp s.Qpos).le
    have i2 : p * A = (q * (p * (A * B + B * K + K * A)) - q * p * (B * K)) / (q * (B + K)) := by
      field_simp
      ring
    have i3 : 1 / q - p * (B * K / (B + K))
        = ((B + K) - q * p * (B * K)) / (q * (B + K)) := by
      field_simp
    rw [i2, i3]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [s.cap_j]
  have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ q + z by linarith)
  have a3 : 1 + q ^ 2 * B ≤ (q + z) * (p * A) + z * ((p + q) * K) := by
    have h := s.Gb
    have hs := s.sum
    clear * - h hs
    obtain rfl : p = 1 - q - z := by linarith
    linarith
  have a4 : q ^ 2 / ((p + q) * y) ≤ q ^ 2 * B := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hU (sq_nonneg q)]
  have a5 : K / (1 + (p + q) * y * K) ≤ B * K / (B + K) := by
    rw [div_le_div_iff₀ (by positivity) hBK]
    linarith [mul_le_mul_of_nonneg_left hU (sq_nonneg K)]
  have a6 := mul_le_mul_of_nonneg_left a5 (show 0 ≤ p * (q + z) by positivity)
  have a7 : (q + z) * (1 / q) = 1 + z / q := by
    field_simp
  linarith

/-- The reciprocal exception of `(a, b, k)` excludes the product `P (a, k, b)`. -/
theorem EPy_not_P (s : CapSys p q z x w l v j y ra rb rk A B K) (h : EPy x w l v y B K) :
    ¬ 1 ≤ w * y * B := by
  intro hP
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hp := s.hp
  have hq := s.hq
  have hz := s.hz
  have hB := s.hB
  have hK := s.hK
  have hU0 : 0 < p + q := by linarith
  have ht : (1 / y - 1 / v) * (y * v) = v - y := by field_simp
  have htK : v * K < 1 / y - 1 / v := by
    have i1 : 0 < (x + w - l - v) * (1 / y - 1 / v - v * K) :=
      lt_of_lt_of_le (mul_pos h1 (by linarith)) h3
    linarith [pos_of_mul_pos_right i1 (by linarith)]
  obtain ⟨hvw, hb⟩ := rec_bound hz s.hx s.hl hw hv hy hB hK ht htK h3 hP
  have hyv : y < v := by
    have : 0 < (1 / y - 1 / v) * (y * v) :=
      mul_pos ((mul_pos hv hK).trans htK) (mul_pos hy hv)
    linarith
  have hwU := s.w_le
  have hU : 1 ≤ (p + q) * y * B := by
    have := mul_le_mul_of_nonneg_right hwU (mul_pos hy hB).le
    linarith
  have k2 : 4 * y ^ 2 * K < 1 := by
    have i1 := mul_lt_mul_of_pos_right htK (show 0 < 4 * y * (y * v) by positivity)
    have i2 : v ^ 2 * (4 * y ^ 2 * K) < v ^ 2 * 1 := by
      have : 4 * y * (v - y) ≤ v ^ 2 := by linarith [sq_nonneg (v - 2 * y)]
      have e : (1 / y - 1 / v) * (4 * y * (y * v)) = 4 * y * (v - y) := by
        rw [← ht]
        ring
      linarith
    exact lt_of_mul_lt_mul_left i2 (sq_nonneg v)
  have k3 : 4 * y * z ≤ (p + q - y) ^ 2 := by
    have i1 : w * (v - y) * (w - v) ≤ (p + q) * (v - y) * (p + q - v) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hwU (by linarith)) (by linarith) (by linarith)
        (mul_nonneg hU0.le (by linarith))
    have i2 := mul_le_mul_of_nonneg_left (hb.trans i1) (show 0 ≤ 4 * y by linarith)
    have i3 := sq_nonneg ((p + q + y) * v - 2 * y * (p + q))
    have i4 : v ^ 2 * (4 * y * z) ≤ v ^ 2 * (p + q - y) ^ 2 := by linarith
    exact le_of_mul_le_mul_left i4 (by positivity)
  have k1 : q * z < (p + q) * y := by
    obtain ⟨f, g, h, hf, hg, hh, hfgh, -, c1, -⟩ := s.units
    have i1 := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right s.hx hB) hq
    have i2 : q * z * B < (p + q) * y * B := by linarith
    exact lt_of_mul_lt_mul_right i2 hB.le
  have k4 : q ≤ z * (q * ((p + q) * K) + 1) := by
    have i1 : q * (p * A) ≤ 1 := by
      obtain ⟨f, g, h, hf, hg, hh, hfgh, -, -, -, -, -, c1⟩ := s.units
      have := mul_le_mul_of_nonneg_right s.hj.le (mul_pos hp s.hA).le
      linarith
    have i2 := mul_le_mul_of_nonneg_left s.rot.pair_ab hq.le
    have i3 := mul_le_mul_of_nonneg_left i1 hz.le
    have e : 1 - z = p + q := by linarith [s.sum]
    rw [e] at i2
    linarith
  have k5 := s.rec_last hU
  have hyU : y < p + q := by linarith [s.v_le]
  refine rec_core (Q := q / (p + q)) (Z := z / (p + q)) (Y := y / (p + q))
    (K := (p + q) ^ 2 * K) (by positivity) ?_ (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [div_lt_one hU0]
    linarith
  · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hU0]
    linarith [s.hy]
  · rwa [div_lt_one hU0]
  · rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) hU0]
    linarith [mul_lt_mul_of_pos_right k1 hU0]
  · have e : 4 * (y / (p + q)) ^ 2 * ((p + q) ^ 2 * K) = 4 * y ^ 2 * K := by field_simp
    rwa [e]
  · have e1 : 4 * (y / (p + q)) * (z / (p + q)) = 4 * y * z / (p + q) ^ 2 := by field_simp
    have e2 : (1 - y / (p + q)) ^ 2 = (p + q - y) ^ 2 / (p + q) ^ 2 := by field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right k3 (by positivity)
  · have e : z / (p + q) * (q / (p + q) * ((p + q) ^ 2 * K) + 1)
        = z * (q * ((p + q) * K) + 1) / (p + q) := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right k4 hU0.le
  · have e1 : (q / (p + q)) ^ 2 / (y / (p + q)) = q ^ 2 / ((p + q) * y) := by field_simp
    have e2 : 1 - q / (p + q) = p / (p + q) := by
      field_simp
      ring
    have e3 : y / (p + q) * ((p + q) ^ 2 * K) = (p + q) * y * K := by field_simp
    have e4 : z / (p + q) / (q / (p + q)) = z / q := by field_simp
    have e5 : z / (p + q) * ((p + q) ^ 2 * K) = z * ((p + q) * K) := by field_simp
    have e6 : p / (p + q) * (q / (p + q) + z / (p + q))
        * ((p + q) ^ 2 * K / (1 + (p + q) * y * K))
        = p * (q + z) * (K / (1 + (p + q) * y * K)) := by field_simp
    rw [e1, e2, e3, e4, e5, e6]
    exact k5

/-! ### The cap estimate for the other endpoint -/

/-- `P (k, a, b)`, `P (b, a, k)` and `x_ka ≤ x_ba` give `c_k (1 - x_ba) (1 - t_a) ≤ c_a`. -/
theorem cap_est (s : CapSys p q z x w l v j y ra rb rk A B K) {f : ℝ}
    (hfQ : f * (A * B + B * K + K * A) = B * K) (h1 : 1 ≤ j * x * B) (h2 : 1 ≤ l * w * K)
    (hjl : j ≤ l) : z * (1 - l) * (1 - f) ≤ p := by
  obtain ⟨f', g, h, hf, hg, hh, hfgh, hfQ', c1, -, c2, c3, -⟩ := s.units
  obtain rfl : f' = f := mul_right_cancel₀ s.Qpos.ne' (hfQ'.trans hfQ.symm)
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have hp := s.hp
  have hq := s.hq
  have hz := s.hz
  have hB := s.hB
  have hK := s.hK
  have hs := s.sum
  have hBK : 0 < B + K := by linarith
  have hf1 : 0 < 1 - f' := by linarith
  have a1 : q ≤ j * (1 - g) := by
    linarith [mul_le_mul_of_nonneg_left h1 hq.le, mul_le_mul_of_nonneg_left c1 hj.le]
  have a2 : z ≤ l * (1 - h) := by
    linarith [mul_le_mul_of_nonneg_left h2 hz.le, mul_le_mul_of_nonneg_left c2 hl.le]
  have a3 : q + z ≤ l * (1 + f') := by
    have i1 := mul_le_mul_of_nonneg_right hjl (show 0 ≤ 1 - g by linarith)
    have e : l * (1 + f') = l * (1 - g) + l * (1 - h) := by
      rw [← mul_add]
      congr 1
      linarith
    linarith
  -- it suffices to bound `z (p + f)`
  suffices hT : z * (p + f') ≤ p * (1 + f') ^ 2 by
    have i1 := mul_le_mul_of_nonneg_left a3 hz.le
    have i2 : z * (1 - l) * (1 + f') ≤ p * (1 + f') ^ 2 := by
      have e : z * (p + f') = z * (1 + f') - z * (q + z) := by
        rw [show p = 1 - q - z by linarith]
        ring
      linarith
    have i3 := mul_le_mul_of_nonneg_right i2 hf1.le
    have i4 : p * (1 + f') ^ 2 * (1 - f') ≤ p * (1 + f') := by
      have : 0 ≤ p * (1 + f') * f' ^ 2 := by positivity
      linarith
    have i5 : (1 + f') * (z * (1 - l) * (1 - f')) ≤ (1 + f') * p := by linarith
    exact le_of_mul_le_mul_left i5 (by linarith)
  have b0 : f' * (B + K) ≤ p * (q + z) * (B * K) := by
    have := mul_le_mul_of_nonneg_left s.ha_le hf.le
    rw [← hfQ]
    linarith
  rcases le_total z q with hc | hc
  · have b1 : q * z * (B + K) ≤ 1 + f' := by
      have i1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s.hx.le hB.le) hq.le
      have i2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s.hw.le hK.le) hz.le
      linarith
    have b2 : (4 * q * z * f') * (B + K) ≤ (p * (q + z) * (1 + f')) * (B + K) := by
      have i1 := mul_le_mul_of_nonneg_left b0 (show 0 ≤ 4 * q * z by positivity)
      have i2 := mul_le_mul_of_nonneg_left (sq_nonneg (B - K))
        (show 0 ≤ p * (q + z) * (q * z) by positivity)
      have i3 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ p * (q + z) * (B + K) by positivity)
      linarith
    have b3 := le_of_mul_le_mul_right b2 hBK
    have b4 : q * (2 * (z * f')) ≤ q * (p * (1 + f')) := by
      have := mul_le_mul_of_nonneg_right hc (show 0 ≤ p * (1 + f') by positivity)
      linarith
    have b5 := le_of_mul_le_mul_left b4 hq
    have b6 := mul_le_mul_of_nonneg_right (show 2 * z ≤ 1 by linarith) hp.le
    have b7 : 0 ≤ p * f' := by positivity
    have b8 : 0 ≤ p * f' ^ 2 := by positivity
    linarith
  · have b1 : (q + z) * (p * A) ≤ 1 := by
      have i1 := mul_le_mul_of_nonneg_right a3 (mul_pos hp s.hA).le
      have i2 := mul_le_mul_of_nonneg_left c3 (show 0 ≤ 1 + f' by linarith)
      linarith [sq_nonneg f']
    have b2 : z ^ 2 * K ≤ (p + z) * (q * B) := by
      have h := s.Gk
      clear * - h hs b1
      obtain rfl : p = 1 - q - z := by linarith
      linarith
    have b3 : z * (q * B) ≤ 1 - g := by
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s.hx.le hB.le) hq.le]
    have b4 : f' * (q * (p + z) + z ^ 2) ≤ p * (q + z) * (p + z) * (q * B) := by
      have i1 := mul_le_mul_of_nonneg_right b0 (show 0 ≤ (p + z) * (q * B) by positivity)
      have i2 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ f' * B by positivity)
      have i3 : (B * K) * (f' * (q * (p + z) + z ^ 2))
          ≤ (B * K) * (p * (q + z) * (p + z) * (q * B)) := by linarith
      exact le_of_mul_le_mul_left i3 (mul_pos hB hK)
    have b5 : (q + z) * (1 - g) ≤ q + (q + z) * f' := by
      have i1 := mul_le_mul_of_nonneg_right s.l_le (show 0 ≤ 1 - h by linarith)
      have e : 1 - g = 1 + f' - (1 - h) := by linarith
      rw [e]
      linarith
    have b6 : z * f' * (q * (p + z) + z ^ 2) ≤ p * (p + z) * (q + (q + z) * f') := by
      have i1 := mul_le_mul_of_nonneg_left b4 hz.le
      have i2 := mul_le_mul_of_nonneg_left b3 (show 0 ≤ p * (q + z) * (p + z) by positivity)
      have i3 := mul_le_mul_of_nonneg_left b5 (show 0 ≤ p * (p + z) by positivity)
      linarith
    have hW : 0 < q * (p + z) + z ^ 2 := by positivity
    have w1 : z * (q * (p + z) + z ^ 2) + (q + z) * q * (p + z) ≤ q * (p + z) + z ^ 2 := by
      have i1 : 0 ≤ p * ((q + z) * (z - q) + q * (p + q)) :=
        mul_nonneg hp.le (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
      clear * - i1 hs
      obtain rfl : p = 1 - q - z := by linarith
      linarith
    have w2 : (q + z) * z * (p + z) ≤ q * (p + z) + z ^ 2 := by
      have i1 : (q + z) * z * (p + z) ≤ (q + z) * z * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have i2 : (q + z) * z + p * q = q * (p + z) + z ^ 2 := by ring
      have := mul_pos hp hq
      linarith
    have b7 := mul_le_mul_of_nonneg_left b6 (show 0 ≤ q + z by linarith)
    have b8 := mul_le_mul_of_nonneg_left w1 (show 0 ≤ p * (1 + f') by positivity)
    have b9 := mul_le_mul_of_nonneg_left w2 (show 0 ≤ p * f' by positivity)
    have b10 : 0 ≤ p * f' ^ 2 * (q * (p + z) + z ^ 2) := by positivity
    have e : z * (p + f') = z * (p * (1 + f')) + z * ((q + z) * f') := by
      have : q + z = 1 - p := by linarith
      rw [this]
      ring
    have fin : (q * (p + z) + z ^ 2) * (z * (p + f'))
        ≤ (q * (p + z) + z ^ 2) * (p * (1 + f') ^ 2) := by
      rw [e]
      linarith
    exact le_of_mul_le_mul_left fin hW

/-! ### The `r` endpoint -/

theorem EPr_basic (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h : EPr x w l v y rb rk B K) :
    rk < ra ∧ rk < rb ∧ j < l ∧ w < l + v ∧ y * l * (rb - rk) ≤ l - j := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  have hrk := s.hrk
  have htK : v * K < rb - rk := by
    have i1 : 0 < (x + w - l - v) * (rb - rk - v * K) :=
      lt_of_lt_of_le (mul_pos h1 (by linarith)) h3
    linarith [pos_of_mul_pos_right i1 (by linarith)]
  have hb : 0 < rb - rk := (mul_pos hv s.hK).trans htK
  have ha : rk < ra := by
    have i1 : 0 < l * (ra - rk) := by
      have := mul_pos hx hb
      have := mul_pos (show 0 < x + w - l - v by linarith) hrk
      linarith [s.row_a, s.row_b]
    linarith [pos_of_mul_pos_right i1 hl.le]
  have hid : y * l * (rb - rk) = (l - j) + (j * v - l * y) * rk := by
    linear_combination l * s.row_k - j * s.row_b
  have hvr : 0 < 1 - v * rk := by
    have := mul_pos hl s.hra
    linarith [s.row_b]
  have hjv : j * v ≤ l * y := by
    have i1 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ y * l * v by positivity)
    have e : y * l * v * (1 / y - 1 / v) = l * (v - y) := by field_simp
    have i2 : 0 ≤ (1 - v * rk) * (l * y - j * v) := by
      rw [e] at i1
      have : y * l * v * (rb - rk) = v * ((l - j) + (j * v - l * y) * rk) := by
        rw [← hid]
        ring
      linarith
    linarith [nonneg_of_mul_nonneg_right i2 hvr]
  have hle : y * l * (rb - rk) ≤ l - j := by
    have := mul_nonneg (sub_nonneg.2 hjv) hrk.le
    linarith
  have hjl : j < l := by
    have : 0 < y * l * (rb - rk) := by positivity
    linarith
  exact ⟨ha, by linarith, hjl, by linarith [s.w_le, s.hv, s.hj], hle⟩

/-- The lower bound for `c_k Δ` out of `P (k, a, b)`. -/
theorem delta_lower (s : CapSys p q z x w l v j y ra rb rk A B K) (hP : 1 ≤ j * x * B) :
    (q + z) * (l - j) < j * l * (z * (x * B - (w - v) * K)) := by
  obtain ⟨f, g, h, hf, hg, hh, hfgh, -, c1, -, c2, c3, -⟩ := s.units
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have a0 := mul_le_mul_of_nonneg_left (s.cap_strong hf hl s.l_le c3) hj.le
  have a2 := mul_lt_mul_of_pos_right s.hv (mul_pos s.hz s.hK)
  have a3 : (q + z) * (x * B) - (1 + f - p * (z * K)) < z * (x * B - (w - v) * K) := by linarith
  have a4 := mul_lt_mul_of_pos_left a3 (mul_pos hj hl)
  have a5 := mul_le_mul_of_nonneg_left hP
    (show 0 ≤ (q + z) * l from mul_nonneg (by linarith [s.hq, s.hz]) hl.le)
  linarith

/-- The `r` exception together with `P (k, a, b)`. -/
theorem EPr_P (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h : EPr x w l v y rb rk B K) (hP : 1 ≤ j * x * B) :
    v < w ∧ y * (l + v) < j * x := by
  obtain ⟨-, hr, hjl, hwl, hle⟩ := s.EPr_basic h
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := h
  have hσ : 0 < rb - rk := by linarith
  have hxσ : x * (rb - rk) < 1 := by
    rw [lt_div_iff₀ hx] at h4
    linarith
  have b1 : (x * B - (w - v) * K) * (l + v) < x * (rb - rk) := by
    have i1 : 0 < (x + w - l - v) * (v * K) :=
      mul_pos (by linarith) (mul_pos hv s.hK)
    have i2 := mul_lt_mul_of_pos_right (show x + w - l - v < x by linarith) hσ
    linarith
  constructor
  · by_contra hc
    push Not at hc
    have i1 := mul_nonneg (mul_nonneg (sub_nonneg.2 hc) s.hK.le) (show 0 ≤ l + v by linarith)
    have i2 := mul_pos (show 0 < l + v - j by linarith) (mul_pos hx s.hB)
    linarith
  · by_contra hc
    push Not at hc
    have i1 := mul_lt_mul_of_pos_left b1 (mul_pos hj hl)
    have i2 := mul_le_mul_of_nonneg_right hc (mul_pos hl hσ).le
    have i3 := mul_le_mul_of_nonneg_right hle (show 0 ≤ l + v by linarith)
    have i4 : (l + v) * (j * l * (x * B - (w - v) * K)) < (l + v) * (l - j) := by linarith
    have i5 := lt_of_mul_lt_mul_left i4 (by linarith)
    have i6 := mul_lt_mul_of_pos_left i5 s.hz
    have i7 := mul_pos s.hq (show 0 < l - j by linarith)
    linarith [s.delta_lower hP]

/-- The `r` exception excludes the three products `P (k, a, b)`, `P (b, a, k)`, `P (k, b, a)`. -/
theorem EPr_three (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h : EPr x w l v y rb rk B K) (h1 : 1 ≤ j * x * B) (h2 : 1 ≤ l * w * K)
    (h3 : 1 ≤ y * l * A) : False := by
  obtain ⟨-, hr, hjl, hwl, hle⟩ := s.EPr_basic h
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  obtain ⟨f, g, h', hf, hg, hh, hfgh, hfQ, -, -, -, c3, -⟩ := s.units
  have hσ : 0 < rb - rk := by linarith
  have a1 : z * (1 - l) ≤ y := by
    have i1 := s.cap_est hfQ h1 h2 hjl.le
    have i2 := mul_le_mul_of_nonneg_left h3 s.hp.le
    have i3 := mul_le_mul_of_nonneg_left c3 hy.le
    have i4 : z * (1 - l) * (1 - f) ≤ y * (1 - f) := by linarith
    exact le_of_mul_le_mul_right i4 (by linarith)
  have a2 : z * (x + w - l - v) < y := by
    have i1 : x + w - l - v < 1 - l := by linarith [s.x_le, s.w_le, s.sum, s.hv]
    linarith [mul_lt_mul_of_pos_left i1 s.hz]
  obtain ⟨⟨-, e2, e3, -⟩, -⟩ := h
  have b1 : (x * B - (w - v) * K) * (l + v) ≤ (x + w - l - v) * (rb - rk) := by
    have i1 : 0 < (x + w - l - v) * (v * K) :=
      mul_pos (by linarith) (mul_pos hv s.hK)
    linarith
  have b2 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ j * l * z from
    (mul_pos (mul_pos hj hl) s.hz).le)
  have b3 := mul_lt_mul_of_pos_right a2 (show 0 < j * l * (rb - rk) by positivity)
  have b4 := mul_le_mul_of_nonneg_left hle hj.le
  have b5 := mul_lt_mul_of_pos_right (s.delta_lower h1) (show 0 < l + v by linarith)
  have b6 : j ≤ (q + z) * (l + v) := by
    have i1 := mul_le_mul_of_nonneg_left s.hv.le (show 0 ≤ q + z by linarith [s.hq, s.hz])
    have i2 := mul_le_mul_of_nonneg_left s.l_le s.hp.le
    have i3 : (q + z) * l + p * l = l := by
      rw [← add_mul, show q + z + p = 1 by linarith [s.sum], one_mul]
    linarith
  have b7 := mul_le_mul_of_nonneg_right b6 (show 0 ≤ l - j by linarith)
  linarith

/-- The row calculation: `F (k, a, b)` and the `r` exception give `x_ka < x_ak`. -/
theorem EPr_F (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h : EPr x w l v y rb rk B K) (hF : j * A ≤ (y - x) * B) :
    x < y ∧ j < w ∧ (y - x) * rb < p * rk := by
  obtain ⟨hr, -⟩ := s.EPr_basic h
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have a1 : 0 < y - x := pos_of_mul_pos_left ((mul_pos hj s.hA).trans_le hF) s.hB.le
  have a2 : (y - x) * rb < (w - j) * rk := by
    linarith [s.row_a, s.row_k, mul_lt_mul_of_pos_left hr hj]
  have a3 : 0 < w - j := pos_of_mul_pos_left ((mul_pos a1 s.hrb).trans a2) s.hrk.le
  refine ⟨by linarith, by linarith, a2.trans ?_⟩
  exact mul_lt_mul_of_pos_right (by linarith [s.w_le, s.hj]) s.hrk

/-- `1 / D_b ≤ x_kb (x_ba + x_bk)`. -/
theorem FF_bound (s : CapSys p q z x w l v j y ra rb rk A B K) (hxy : x < y) (hjl : j < l)
    (hF1 : j * A ≤ (y - x) * B) (hF2 : v * K ≤ (l - j) * A) : 1 ≤ y * (l + v) * B := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have hp := s.hp
  have hq := s.hq
  have hz := s.hz
  have hA := s.hA
  have hB := s.hB
  have hK := s.hK
  have hyz : z < y := s.hx.trans hxy
  have hs := s.sum
  rcases le_total q p with hc | hc
  · have a1 := s.rot.rot.pair_ab
    have a2 : q * K ≤ (l - q) * B := by
      have i1 : v * (j * K) ≤ v * ((l - j) * B) := by
        have k1 := mul_le_mul_of_nonneg_left hF2 hj.le
        have k2 := mul_le_mul_of_nonneg_left hF1 (show 0 ≤ l - j by linarith)
        have k3 := mul_le_mul_of_nonneg_right (show y - x ≤ v by linarith [s.y_le, s.hx, s.hv])
          (mul_nonneg (show 0 ≤ l - j by linarith) hB.le)
        linarith
      have i2 := le_of_mul_le_mul_left i1 hv
      have i3 := mul_le_mul_of_nonneg_right s.hj.le (add_pos hK hB).le
      have i4 : j * (K + B) ≤ l * B := by linarith
      linarith
    have a3 := mul_le_mul_of_nonneg_left a2 hz.le
    have a4 : q * (p + z) + z * (l - q) ≤ y * (l + v) := by
      have k1 := mul_le_mul_of_nonneg_left (show q ≤ y by linarith [s.hy]) hp.le
      have k2 := mul_le_mul_of_nonneg_left hyz.le hl.le
      have k3 := mul_le_mul_of_nonneg_left s.hv.le hy.le
      linarith
    have a5 := mul_le_mul_of_nonneg_right a4 hB.le
    have e : 1 - q = p + z := by linarith
    rw [e] at a1
    linarith
  · have a1 := s.pair_ab
    have a2 : q * A ≤ (y - z) * B := by
      have k1 := mul_le_mul_of_nonneg_right s.hj.le hA.le
      have k2 := mul_le_mul_of_nonneg_right s.hx.le hB.le
      linarith
    have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ p * (q + z) by positivity)
    have a4 : p * (q + z) * (y - z) + p * q * q ≤ q * (y * (l + v)) := by
      have k1 := mul_nonneg hq.le (mul_nonneg hq.le (sub_nonneg.2 s.hy.le))
      have k2 := mul_nonneg (mul_pos hp hz).le (show 0 ≤ q - (y - z) by linarith [s.y_le])
      have k3 := mul_le_mul_of_nonneg_left (show p + q ≤ l + v by linarith [s.hv, s.hj])
        (mul_pos hq hy).le
      linarith
    have a5 := mul_le_mul_of_nonneg_right a4 hB.le
    have e : 1 - p = q + z := by linarith
    rw [e] at a1
    have a6 := mul_le_mul_of_nonneg_left a1 hq.le
    have a7 : q * 1 ≤ q * (y * (l + v) * B) := by linarith
    exact le_of_mul_le_mul_left a7 hq

/-- The `r` exception of `(a, b, k)` excludes `F (k, a, b)` together with `F (b, k, a)`. -/
theorem EPr_FF (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h : EPr x w l v y rb rk B K) (hF1 : j * A ≤ (y - x) * B) (hF2 : v * K ≤ (l - j) * A) :
    False := by
  obtain ⟨-, hr, hjl, hwl, -⟩ := s.EPr_basic h
  obtain ⟨hxy, -, hrr⟩ := s.EPr_F h hF1
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have hp := s.hp
  have hq := s.hq
  have hz := s.hz
  have hA := s.hA
  have hB := s.hB
  have hK := s.hK
  have hrb := s.hrb
  have hσ : 0 < rb - rk := by linarith
  have a1 : p * K ≤ z * A := by
    have k1 := mul_le_mul_of_nonneg_right s.hv.le hK.le
    have k2 := mul_le_mul_of_nonneg_right (show l - j ≤ z by linarith [s.l_le, s.hj]) hA.le
    linarith
  have a2 : q * A * rb < p * B * rk := by
    have k1 := mul_le_mul_of_nonneg_right s.hj.le hA.le
    have k2 := mul_le_mul_of_nonneg_right (k1.trans hF1) hrb.le
    have k3 := mul_lt_mul_of_pos_right hrr hB
    linarith
  have a3 : q * K * rb < x * B * rk := by
    have k1 := mul_le_mul_of_nonneg_left a1 (mul_pos hq hrb).le
    have k2 := mul_lt_mul_of_pos_left a2 hz
    have k3 : p * (q * K * rb) < p * (z * B * rk) := by linarith
    have k4 := lt_of_mul_lt_mul_left k3 hp.le
    have k5 := mul_lt_mul_of_pos_right s.hx (mul_pos hB s.hrk)
    linarith
  have a4 := s.FF_bound hxy hjl hF1 hF2
  have a5 : y * rb ≤ 1 := by linarith [s.row_k, mul_pos hj s.hra]
  have a6 : rb ≤ (l + v) * B := by
    have k1 := mul_le_mul_of_nonneg_left a4 hrb.le
    have k2 := mul_le_mul_of_nonneg_right a5
      (show 0 ≤ (l + v) * B from mul_nonneg (by linarith) hB.le)
    linarith
  have b1 : x * B * (rb - rk) < (x * B - (w - v) * K) * rb := by
    have k1 := mul_lt_mul_of_pos_right (show w - v < q by linarith [s.w_le, s.hv])
      (mul_pos hK hrb)
    linarith
  obtain ⟨⟨-, e2, e3, -⟩, -⟩ := h
  have b2 : (x * B - (w - v) * K) * (l + v) ≤ x * (rb - rk) := by
    have i1 : 0 < (x + w - l - v) * (v * K) :=
      mul_pos (by linarith) (mul_pos hv hK)
    have i2 := mul_lt_mul_of_pos_right (show x + w - l - v < x by linarith) hσ
    linarith
  have b3 := mul_lt_mul_of_pos_right b1 (show 0 < l + v by linarith)
  have b4 := mul_le_mul_of_nonneg_right b2 hrb.le
  have b5 := mul_le_mul_of_nonneg_left a6 (mul_pos hx hσ).le
  linarith

end CapSys

/-! ### Propagation around the six orders -/

/-- A reciprocal inequality `1 / v + 1 / x ≤ 1 / y` puts `y` below both. -/
theorem G_lt (hx : 0 < x) (hv : 0 < v) (hy : 0 < y) (h : y * v ≤ x * (v - y)) :
    y < x ∧ y < v := by
  constructor
  · have : 0 < (x - y) * v := by linarith [mul_pos hx hy]
    linarith [pos_of_mul_pos_left this hv.le]
  · have : 0 < x * (v - y) := (mul_pos hy hv).trans_le h
    linarith [pos_of_mul_pos_right this hx.le]

theorem EPy_lt (hv : 0 < v) (hy : 0 < y) (hK : 0 < K) (hs : 0 < l + v)
    (h : EPy x w l v y B K) : y < v := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have i1 : 0 < (x + w - l - v) * (1 / y - 1 / v - v * K) :=
    lt_of_lt_of_le (mul_pos h1 hs) h3
  have i2 := pos_of_mul_pos_right i1 (by linarith)
  have i3 : 1 / v < 1 / y := by linarith [mul_pos hv hK]
  exact (one_div_lt_one_div hv hy).1 i3

namespace CapSys

/-- `x_ka / x_ba + x_kb / x_ab > 1`. -/
theorem row_cross (s : CapSys p q z x w l v j y ra rb rk A B K) : x * l < j * x + y * l := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have a1 : l * ra < 1 := by linarith [s.row_b, mul_pos hv s.hrk]
  have a2 : x * rb < 1 := by linarith [s.row_a, mul_pos hw s.hrk]
  have b1 := mul_lt_mul_of_pos_left a1 (mul_pos hj hx)
  have b2 := mul_lt_mul_of_pos_left a2 (mul_pos hy hl)
  have e : x * l = x * l * (j * ra + y * rb) := by rw [s.row_k, mul_one]
  linarith

theorem no_EPr (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h : SixSeg x w l v j y ra rb rk A B K) : ¬ EPr x w l v y rb rk B K := by
  intro hE
  obtain ⟨hra, hrb, hjl, hwl, -⟩ := s.EPr_basic hE
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have hδ : l + v < x + w := hE.1.2.1
  have hP1 : 1 ≤ j * x * B := by
    rcases h.kab with h1 | h1 | h1 | h1 | h1
    · exact h1
    · linarith [(G_lt hj hx hl h1).1]
    · obtain ⟨-, hjw, -⟩ := s.EPr_F hE h1
      rcases h.bka with h2 | h2 | h2 | h2 | h2
      · exact absurd h2 (s.rot.F_not_P h1)
      · linarith [(G_lt hv hj hw h2).2]
      · exact (s.EPr_FF hE h1 h2).elim
      · linarith [(s.rot.rot.EPr_basic h2).2.1, (s.rot.rot.EPr_basic h2).1]
      · linarith [EPy_lt hj hw s.hA (by linarith) h2]
    · linarith [(s.rot.EPr_basic h1).1]
    · have hlx := EPy_lt hx hl s.hB (by linarith) h1
      rcases h.kba with h2 | h2 | h2 | h2 | h2
      · exact absurd h2 (s.rot.EPy_not_P h1)
      · linarith [(G_lt hy hl hx h2).2]
      · have : 0 < (j - l) * A := (mul_pos hy s.hB).trans_le h2
        linarith [pos_of_mul_pos_left this s.hA.le]
      · linarith [(s.swap.rot.rot.EPr_basic h2).1]
      · linarith [EPy_lt hl hx s.hA (by linarith) h2]
  obtain ⟨hvw, hyx⟩ := s.EPr_P hE hP1
  have hyx' : y < x := by
    have k1 := mul_lt_mul_of_pos_right (show j < l + v by linarith) hx
    have k2 : (l + v) * y < (l + v) * x := by linarith
    exact lt_of_mul_lt_mul_left k2 (by linarith)
  have hP2 : 1 ≤ l * w * K := by
    rcases h.bak with h1 | h1 | h1 | h1 | h1
    · exact h1
    · have k1 := s.row_cross
      have k2 := mul_le_mul_of_nonneg_left h1 hx.le
      have k3 := mul_lt_mul_of_pos_right k1 hw
      have k4 : l * (j * x) < l * (y * w) := by linarith
      have k5 := lt_of_mul_lt_mul_left k4 hl.le
      have k6 := mul_lt_mul_of_pos_left hwl hy
      linarith
    · have : 0 < (v - w) * K := (mul_pos hl s.hA).trans_le h1
      linarith [pos_of_mul_pos_left this s.hK.le]
    · linarith [h1.1.2.1]
    · linarith [h1.2.1]
  have hP3 : 1 ≤ y * l * A := by
    rcases h.kba with h2 | h2 | h2 | h2 | h2
    · exact h2
    · linarith [(G_lt hy hl hx h2).1]
    · have : 0 < (j - l) * A := (mul_pos hy s.hB).trans_le h2
      linarith [pos_of_mul_pos_left this s.hA.le]
    · linarith [(s.swap.rot.rot.EPr_basic h2).1]
    · exact absurd hP1 (s.swap.rot.rot.EPy_not_P h2)
  exact s.EPr_three hE hP1 hP2 hP3

theorem no_EPy (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h : SixSeg x w l v j y ra rb rk A B K) : ¬ EPy x w l v y B K := by
  intro hE
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have hyv := EPy_lt hv hy s.hK (by linarith) hE
  have hδ : l + v < x + w := hE.2.1
  have hF : w * K ≤ (x - y) * B := by
    rcases h.akb with h1 | h1 | h1 | h1 | h1
    · exact absurd h1 (s.EPy_not_P hE)
    · linarith [(G_lt hw hy hv h1).2]
    · exact h1
    · exact absurd h1 (s.swap.no_EPr h.swap)
    · linarith [EPy_lt hy hv s.hB (by linarith) h1]
  have hyx : y < x := by
    have : 0 < (x - y) * B := (mul_pos hw s.hK).trans_le hF
    linarith [pos_of_mul_pos_left this s.hB.le]
  rcases h.bak with h1 | h1 | h1 | h1 | h1
  · exact s.swap.F_not_P hF h1
  · obtain ⟨hjl, hjw⟩ := G_lt hl hw hj h1
    have hwl : w < l + v := by linarith [s.w_le, s.hv, s.hj]
    have hjx : j * x < y * w := by
      have k1 := s.row_cross
      have k2 := mul_le_mul_of_nonneg_left h1 hx.le
      have k3 := mul_lt_mul_of_pos_right k1 hw
      have k4 : l * (j * x) < l * (y * w) := by linarith
      exact lt_of_mul_lt_mul_left k4 hl.le
    have hnP : ¬ 1 ≤ j * x * B := by
      intro hP
      obtain ⟨-, -, e3, e4⟩ := hE
      have ht : 0 < 1 / y - 1 / v := by
        linarith [(one_div_lt_one_div hv hy).2 hyv]
      have i0 : x * (1 / y - 1 / v) < 1 := by
        rw [lt_div_iff₀ hx] at e4
        linarith
      have i1 : 0 < (x + w - l - v) * (v * K) := mul_pos (by linarith) (mul_pos hv s.hK)
      have i2 := mul_lt_mul_of_pos_right (show x + w - l - v < x by linarith) ht
      have i3 : y * B ≤ x * B - (w - v) * K := by linarith [mul_pos hv s.hK]
      have i4 := mul_le_mul_of_nonneg_right i3 (show 0 ≤ l + v by linarith)
      have i5 := mul_lt_mul_of_pos_right hjx s.hB
      have i6 := mul_lt_mul_of_pos_right hwl (mul_pos hy s.hB)
      linarith
    rcases h.kab with h2 | h2 | h2 | h2 | h2
    · exact hnP h2
    · linarith [(G_lt hj hx hl h2).1]
    · have : 0 < (y - x) * B := (mul_pos hj s.hA).trans_le h2
      linarith [pos_of_mul_pos_left this s.hB.le]
    · exact s.rot.no_EPr h.rot h2
    · linarith [h2.2.1]
  · have hwv : w < v := by
      have : 0 < (v - w) * K := (mul_pos hl s.hA).trans_le h1
      linarith [pos_of_mul_pos_left this s.hK.le]
    rcases h.kba with h2 | h2 | h2 | h2 | h2
    · exact s.swap.rot.F_not_P h1 h2
    · linarith [(G_lt hy hl hx h2).1]
    · exact s.swap.F_not_P hF (by
        have := s.swap.rot.cycle (Or.inr h1) (Or.inr h2) (Or.inr hF)
        linarith)
    · exact s.swap.rot.rot.no_EPr h.swap.rot.rot h2
    · linarith [EPy_lt hl hx s.hA (by linarith) h2]
  · linarith [h1.1.2.1]
  · linarith [h1.2.1]

/-- Without endpoint exceptions only `P`, `G*`, `F` are left. -/
theorem three_left (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h : SixSeg x w l v j y ra rb rk A B K) :
    1 ≤ x * v * K ∨ y * v ≤ x * (v - y) ∨ x * B ≤ (w - v) * K := by
  rcases h.abk with h1 | h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)
  · exact (s.no_EPr h h1).elim
  · exact (s.no_EPy h h1).elim

/-- `G* (a, b, k)` excludes the product `P (a, k, b)`. -/
theorem G_not_P (s : CapSys p q z x w l v j y ra rb rk A B K) (hG : y * v ≤ x * (v - y)) :
    ¬ 1 ≤ w * y * B := by
  intro hP
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  obtain ⟨hyx, hyv⟩ := G_lt hx hv hy hG
  have hp := s.hp
  have hq := s.hq
  have hQ := s.Qpos
  have hB := s.hB
  -- the cap of `x` and the product bound `x` by `y`; every entry into `k` is at most `p + q`
  obtain ⟨f, g, h, hf, hg, hh, hfgh, -, c1, -⟩ := s.units
  have a1 : q * x < (p + q) * y := by
    have k1 := mul_le_mul_of_nonneg_right s.w_le (mul_pos hy hB).le
    have k2 : q * x * B < (p + q) * y * B := by linarith
    exact lt_of_mul_lt_mul_right k2 hB.le
  have a2 : p * x < y * x := mul_lt_mul_of_pos_right s.hy hx
  have a3 : v * (x - y) ≤ (p + q) * (x - y) :=
    mul_le_mul_of_nonneg_right s.v_le (by linarith)
  have a4 : y * x ≤ (p + q) * (x - y) := by linarith
  linarith

theorem no_G (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h : SixSeg x w l v j y ra rb rk A B K) : ¬ y * v ≤ x * (v - y) := by
  intro hG
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  obtain ⟨hyx, hyv⟩ := G_lt hx hv hy hG
  refine s.G_not_P hG (s.swap.cycle ?_ ?_ ?_)
  · rcases s.swap.three_left h.swap with h1 | h1 | h1
    · exact Or.inl h1
    · linarith [(G_lt hw hy hv h1).2]
    · exact Or.inr h1
  · rcases s.swap.rot.three_left h.swap.rot with h1 | h1 | h1
    · exact Or.inl h1
    · exfalso
      have k1 := s.row_cross
      -- `y / x ≤ 1 - y / v` and `j / l ≤ 1 - j / w`, while `y / v + j / w > 1`
      have k2 : v * w < y * w + j * v := by
        have i1 := mul_le_mul_of_nonneg_right s.v_le hw.le
        have i2 := mul_le_mul_of_nonneg_left s.w_le hv.le
        have i3 := mul_lt_mul_of_pos_right s.hy hw
        have i4 := mul_lt_mul_of_pos_right s.hj hv
        rcases le_total w v with hc | hc
        · have i5 := mul_le_mul_of_nonneg_left hc s.hq.le
          linarith
        · linarith [mul_le_mul_of_nonneg_left hc s.hp.le]
      have k3 := mul_lt_mul_of_pos_right k1 (mul_pos hv hw)
      have k4 := mul_lt_mul_of_pos_right k2 (mul_pos hx hl)
      have k5 := mul_le_mul_of_nonneg_right hG (mul_pos hl hw).le
      have k6 := mul_le_mul_of_nonneg_right h1 (mul_pos hx hv).le
      linarith
    · exact Or.inr h1
  · rcases s.swap.rot.rot.three_left h.swap.rot.rot with h1 | h1 | h1
    · exact Or.inl h1
    · linarith [(G_lt hy hl hx h1).1]
    · exact Or.inr h1

theorem prod_or_F (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h : SixSeg x w l v j y ra rb rk A B K) :
    1 ≤ x * v * K ∨ x * B ≤ (w - v) * K := by
  rcases s.three_left h with h1 | h1 | h1
  · exact Or.inl h1
  · exact (s.no_G h h1).elim
  · exact Or.inr h1

theorem prod (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h : SixSeg x w l v j y ra rb rk A B K) : 1 ≤ x * v * K :=
  s.cycle (s.prod_or_F h) (s.rot.prod_or_F h.rot) (s.rot.rot.prod_or_F h.rot.rot)

end CapSys

/-! ### Statements in plain form -/

/-- The numerator of the affine function `M (s)` of the segment `(a, b, k)`:
`M (s) (x + w) (l + v)`. -/
def segM (x w l v B K s : ℝ) : ℝ :=
  s * ((l + v) - (x + w)) + (l + v) * x * (B + K) - l * (x + w) * K

/-- The segment of `(a, b, k)` fails: one of `P`, `G*`, `F`, `EP`. -/
def SegFails (x w l v y rb rk B K : ℝ) : Prop :=
  1 ≤ x * v * K ∨ 1 / x + 1 / v ≤ 1 / y ∨ x * B ≤ (w - v) * K ∨
    (v * K < max (rb - rk) (1 / y - 1 / v) ∧ max (rb - rk) (1 / y - 1 / v) < 1 / x ∧
      0 < (x + w) / (l + v) - 1 ∧ 0 < segM x w l v B K (v * K) ∧
      segM x w l v B K (max (rb - rk) (1 / y - 1 / v)) ≤ 0)

/-- The segment of `(a, b, k)` gives no view, in the form that the geometry supplies. -/
def SegNoView (x w l v y rb rk B K : ℝ) : Prop :=
  1 ≤ x * v * K ∨ y * v ≤ x * (v - y) ∨
    (segM x w l v B K (1 / x) ≤ 0 ∧ (segM x w l v B K (v * K) ≤ 0 ∨
      segM x w l v B K (rb - rk) ≤ 0 ∨ segM x w l v B K (1 / y - 1 / v) ≤ 0))

theorem segM_eq (s : ℝ) : segM x w l v B K s
    = (x * B - (w - v) * K) * (l + v) - (x + w - l - v) * (s - v * K) := by
  unfold segM
  ring

theorem SegFails.seg (hx : 0 < x) (hl : 0 < l) (hv : 0 < v) (hy : 0 < y)
    (h : SegFails x w l v y rb rk B K) : Seg x w l v y rb rk B K := by
  rcases h with h | h | h | ⟨-, h2, h3, h4, h5⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ?_)
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ x * v * y by positivity)
    have e1 : (1 / x + 1 / v) * (x * v * y) = v * y + x * y := by field_simp
    have e2 : 1 / y * (x * v * y) = x * v := by field_simp
    rw [e1, e2] at this
    linarith
  · exact Or.inr (Or.inr (Or.inl h))
  · have hs : 0 < l + v := by linarith
    rw [segM_eq] at h4 h5
    have a1 : 0 < x * B - (w - v) * K := pos_of_mul_pos_left (by linarith) hs.le
    have a2 : l + v < x + w := by
      rwa [sub_pos, one_lt_div hs] at h3
    rcases le_total (1 / y - 1 / v) (rb - rk) with hm | hm
    · rw [max_eq_left hm] at h2 h5
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨a1, a2, by linarith, h2⟩, hm⟩)))
    · rw [max_eq_right hm] at h2 h5
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a1, a2, by linarith, h2⟩)))

/-- The two forms of failure: `SegNoView` gives one of `P`, `G*`, `F`, `EP`. -/
theorem SegNoView.seg (hx : 0 < x) (hl : 0 < l) (hv : 0 < v) (hy : 0 < y) (hrk : 0 < rk)
    (hr : x * rb < 1) (h : SegNoView x w l v y rb rk B K) : Seg x w l v y rb rk B K := by
  have hs : 0 < l + v := by linarith
  by_cases hP : 1 ≤ x * v * K
  · exact Or.inl hP
  by_cases hG : y * v ≤ x * (v - y)
  · exact Or.inr (Or.inl hG)
  by_cases hF : x * B ≤ (w - v) * K
  · exact Or.inr (Or.inr (Or.inl hF))
  push Not at hP hG hF
  rcases h with h | h | ⟨h1, h2⟩
  · linarith
  · linarith
  have a1 : 0 < x * B - (w - v) * K := by linarith
  have a1s := mul_pos a1 hs
  have hT : v * K < 1 / x := by
    rw [lt_div_iff₀ hx]
    linarith
  have hE1 : rb - rk < 1 / x := by
    rw [lt_div_iff₀ hx]
    linarith [mul_pos hrk hx]
  have hE2 : 1 / y - 1 / v < 1 / x := by
    rw [div_sub_div _ _ hy.ne' hv.ne', div_lt_div_iff₀ (by positivity) hx]
    linarith
  simp only [segM_eq] at h1 h2
  have a2 : 0 < x + w - l - v := by
    have : 0 < (x + w - l - v) * (1 / x - v * K) := by linarith
    exact pos_of_mul_pos_left this (by linarith)
  have key : (x * B - (w - v) * K) * (l + v) ≤ (x + w - l - v) * (rb - rk - v * K) ∨
      (x * B - (w - v) * K) * (l + v) ≤ (x + w - l - v) * (1 / y - 1 / v - v * K) := by
    rcases h2 with h2 | h2 | h2
    · rw [sub_self, mul_zero] at h2
      linarith
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases key with h3 | h3
  · rcases le_total (1 / y - 1 / v) (rb - rk) with hm | hm
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨a1, by linarith, h3, hE1⟩, hm⟩)))
    · have := mul_le_mul_of_nonneg_left hm a2.le
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a1, by linarith, by linarith, hE2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a1, by linarith, h3, hE2⟩)))

/-- All six products, from the six segments in the split form. -/
theorem CapSys.six (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h : SixSeg x w l v j y ra rb rk A B K) :
    1 ≤ x * v * K ∧ 1 ≤ j * x * B ∧ 1 ≤ v * j * A ∧
      1 ≤ w * y * B ∧ 1 ≤ l * w * K ∧ 1 ≤ y * l * A :=
  ⟨s.prod h, s.rot.prod h.rot, s.rot.rot.prod h.rot.rot, s.swap.prod h.swap,
    s.swap.rot.prod h.swap.rot, s.swap.rot.rot.prod h.swap.rot.rot⟩

/-- Under the row equations, the lower bounds, the six caps and `G_i ≥ 0`: if each of the six
segments fails, then all six products hold. -/
theorem six_products_of_segFails (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h1 : SegFails x w l v y rb rk B K) (h2 : SegFails j y w x l ra rb A B)
    (h3 : SegFails v l y j w rk ra K A) (h4 : SegFails w x j y v rk rb K B)
    (h5 : SegFails l v x w j ra rk A K) (h6 : SegFails y j v l x rb ra B A) :
    1 ≤ x * v * K ∧ 1 ≤ j * x * B ∧ 1 ≤ v * j * A ∧
      1 ≤ w * y * B ∧ 1 ≤ l * w * K ∧ 1 ≤ y * l * A := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  exact s.six ⟨h1.seg hx hl hv hy, h2.seg hj hw hx hl, h3.seg hv hy hj hw, h4.seg hw hj hy hv,
    h5.seg hl hx hw hj, h6.seg hy hv hl hx⟩

/-- The same with the failure of a segment in the form that the geometry supplies. -/
theorem six_products_of_segNoView (s : CapSys p q z x w l v j y ra rb rk A B K)
    (h1 : SegNoView x w l v y rb rk B K) (h2 : SegNoView j y w x l ra rb A B)
    (h3 : SegNoView v l y j w rk ra K A) (h4 : SegNoView w x j y v rk rb K B)
    (h5 : SegNoView l v x w j ra rk A K) (h6 : SegNoView y j v l x rb ra B A) :
    1 ≤ x * v * K ∧ 1 ≤ j * x * B ∧ 1 ≤ v * j * A ∧
      1 ≤ w * y * B ∧ 1 ≤ l * w * K ∧ 1 ≤ y * l * A := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have e1 := mul_pos hw s.hrk
  have e2 := mul_pos hx s.hrb
  have e3 := mul_pos hl s.hra
  have e4 := mul_pos hv s.hrk
  have e5 := mul_pos hj s.hra
  have e6 := mul_pos hy s.hrb
  exact s.six ⟨h1.seg hx hl hv hy s.hrk (by linarith [s.row_a]),
    h2.seg hj hw hx hl s.hrb (by linarith [s.row_k]),
    h3.seg hv hy hj hw s.hra (by linarith [s.row_b]),
    h4.seg hw hj hy hv s.hrb (by linarith [s.row_a]),
    h5.seg hl hx hw hj s.hrk (by linarith [s.row_b]),
    h6.seg hy hv hl hx s.hra (by linarith [s.row_k])⟩

/-- The hypotheses are satisfiable: the symmetric point `c = 1/3`, `x = 7/12`, `r = 6/7`,
`D = 3`. -/
theorem capSys_symmetric :
    CapSys (1 / 3) (1 / 3) (1 / 3) (7 / 12) (7 / 12) (7 / 12) (7 / 12) (7 / 12) (7 / 12)
      (6 / 7) (6 / 7) (6 / 7) 3 3 3 := by
  constructor <;> norm_num

theorem segFails_symmetric :
    SegFails (7 / 12) (7 / 12) (7 / 12) (7 / 12) (7 / 12) (6 / 7) (6 / 7) 3 3 :=
  Or.inl (by norm_num)

/-- The `r` exception alone is compatible with the other hypotheses. -/
example :
    CapSys (127 / 1000) (419 / 1000) (227 / 500) (141 / 250) (7516 / 15525) (51 / 100) (8557 /
      62100) (453 / 1000) (187771 / 1240000) (1793 / 1000) (31 / 25) (621 / 1000) (10 / 1) (39 /
      20) (141 / 50) ∧
    EPr (141 / 250) (7516 / 15525) (51 / 100) (8557 / 62100) (187771 / 1240000) (31 / 25) (621 /
      1000) (39 / 20) (141 / 50) := by
  constructor
  · constructor <;> norm_num
  · norm_num [EPr, EndBad]

/-- The reciprocal exception alone is compatible with the other hypotheses. -/
example :
    CapSys (169 / 1000) (139 / 250) (11 / 40) (33 / 100) (3911 / 6405) (331 / 1000) (1259 /
      3000) (61 / 100) (14783 / 66000) (1397 / 1000) (33 / 50) (1281 / 1000) (15 / 2) (57 / 25)
      (177 / 50) ∧
    EPy (33 / 100) (3911 / 6405) (331 / 1000) (1259 / 3000) (14783 / 66000) (57 / 25) (177 / 50) := by
  constructor
  · constructor <;> norm_num
  · norm_num [EPy, EndBad]

/-- The hypotheses of `CapSys.cap_est` hold at the symmetric point. -/
example : (1 / 3 : ℝ) * (3 * 3 + 3 * 3 + 3 * 3) = 3 * 3 ∧ (1 : ℝ) ≤ 7 / 12 * (7 / 12) * 3 := by
  norm_num

end MinimalityExtra.EndpointProducts
