module

public import MinimalityExtra.PiercingSumOne.EndpointProducts

@[expose] public section

/-!
# Six failing segments force all six caps

Letters as in `EndpointProducts`: three indices `a, b, k`,
`p, q, z = c_a, c_b, c_k`, `x, w = x_ab, x_ak`, `l, v = x_ba, x_bk`, `j, y = x_ka, x_kb`,
`ra, rb, rk = r_a, r_b, r_k` and `A, B, K = D_a, D_b, D_k`.  Write `Q = A B + B K + K A`.
The cap for `(a, b)` is `q x Q ≤ A + K`.  If it fails, a view leaves the guard
`l (x Q + (A + K) / x) ≤ K`.  Main results: `cap_ab` (one cap from three segments),
`GuardSys.capSys` (all six caps), `GuardSys.six_products` (all six products).
-/

namespace MinimalityExtra.FailedCap

open EndpointProducts

/-- The row equations, the lower bounds `x_ij > c_k` and `G_i ≥ 0`. -/
structure RowSys (p q z x w l v j y ra rb rk A B K : ℝ) : Prop where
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
  Ga : 1 + p * A ≤ (1 - p) * (p * A) + (1 - q) * (q * B) + (1 - z) * (z * K)
  Gb : 1 + q * B ≤ (1 - p) * (p * A) + (1 - q) * (q * B) + (1 - z) * (z * K)
  Gk : 1 + z * K ≤ (1 - p) * (p * A) + (1 - q) * (q * B) + (1 - z) * (z * K)

/-- The cap for `(a, b)`, or the guard. -/
def CapOrGuard (q x l A B K : ℝ) : Prop :=
  q * x * (A * B + B * K + K * A) ≤ A + K ∨
    l * (x * (A * B + B * K + K * A) + (A + K) / x) ≤ K

/-- The rule `x_ij > x_ji`, or `r_j < r_i`, or `c_i x_kj ≤ c_j x_ki`. -/
def Rule (xij xji ri rj ci cj xkj xki : ℝ) : Prop :=
  xji < xij ∨ rj < ri ∨ ci * xkj ≤ cj * xki

/-- The cap for `(a, b)` fails, and the guard holds. -/
structure Failed (q x l A B K : ℝ) : Prop where
  fail : A + K < q * x * (A * B + B * K + K * A)
  guard : l * (x * x * (A * B + B * K + K * A) + (A + K)) ≤ K * x

variable {p q z x w l v j y ra rb rk A B K : ℝ}

theorem CapOrGuard.cap_or_failed (h : CapOrGuard q x l A B K) (hx : 0 < x) :
    q * x * (A * B + B * K + K * A) ≤ A + K ∨ Failed q x l A B K := by
  by_cases hc : q * x * (A * B + B * K + K * A) ≤ A + K
  · exact Or.inl hc
  · refine Or.inr ⟨not_le.mp hc, ?_⟩
    have h1 := mul_le_mul_of_nonneg_right (h.resolve_left hc) hx.le
    have h2 : l * (x * (A * B + B * K + K * A) + (A + K) / x) * x
        = l * (x * x * (A * B + B * K + K * A) + (A + K)) := by
      field_simp
    linarith

/-! ### Estimates without segments -/

/-- `1 ≤ (1 - c₁) d₁ + c₁ d₂`. -/
theorem one_le_mix {c₁ c₂ c₃ d₁ d₂ d₃ : ℝ} (sum : c₁ + c₂ + c₃ = 1) (h₃ : 0 < c₃)
    (h₃' : c₃ < 1)
    (G₂ : 1 + d₂ ≤ (1 - c₁) * d₁ + (1 - c₂) * d₂ + (1 - c₃) * d₃)
    (G₃ : 1 + d₃ ≤ (1 - c₁) * d₁ + (1 - c₂) * d₂ + (1 - c₃) * d₃) :
    1 ≤ (1 - c₁) * d₁ + c₁ * d₂ := by
  obtain rfl : c₁ = 1 - c₂ - c₃ := by linarith
  rcases le_total d₂ d₃ with h | h
  · nlinarith [mul_nonneg h₃.le (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h₃'.le) (sub_nonneg.2 h)]

namespace RowSys

theorem rot (s : RowSys p q z x w l v j y ra rb rk A B K) :
    RowSys z p q j y w x v l rk ra rb K A B where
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
  Ga := by linarith [s.Gk]
  Gb := by linarith [s.Ga]
  Gk := by linarith [s.Gb]

theorem swap (s : RowSys p q z x w l v j y ra rb rk A B K) :
    RowSys p z q w x j y l v ra rk rb A K B where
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
  Ga := by linarith [s.Ga]
  Gb := by linarith [s.Gk]
  Gk := by linarith [s.Gb]

theorem posQ (s : RowSys p q z x w l v j y ra rb rk A B K) :
    0 < A * B + B * K + K * A := by
  have := mul_pos s.hA s.hB
  have := mul_pos s.hB s.hK
  have := mul_pos s.hK s.hA
  linarith

theorem posx (s : RowSys p q z x w l v j y ra rb rk A B K) :
    0 < x ∧ 0 < w ∧ 0 < l ∧ 0 < v ∧ 0 < j ∧ 0 < y :=
  ⟨s.hz.trans s.hx, s.hq.trans s.hw, s.hz.trans s.hl, s.hp.trans s.hv, s.hq.trans s.hj,
    s.hp.trans s.hy⟩

theorem mix_ab (s : RowSys p q z x w l v j y ra rb rk A B K) :
    1 ≤ (1 - p) * (p * A) + p * (q * B) :=
  one_le_mix s.sum s.hz (by linarith [s.sum, s.hp, s.hq]) s.Gb s.Gk

theorem mix_ba (s : RowSys p q z x w l v j y ra rb rk A B K) :
    1 ≤ (1 - q) * (q * B) + q * (p * A) := by
  have := s.rot.rot.swap.mix_ab
  linarith

theorem mix_bk (s : RowSys p q z x w l v j y ra rb rk A B K) :
    1 ≤ (1 - q) * (q * B) + q * (z * K) := s.rot.rot.mix_ab

theorem mix_ka (s : RowSys p q z x w l v j y ra rb rk A B K) :
    1 ≤ (1 - z) * (z * K) + z * (p * A) := s.rot.mix_ab

theorem mix_kb (s : RowSys p q z x w l v j y ra rb rk A B K) :
    1 ≤ (1 - z) * (z * K) + z * (q * B) := by
  have := s.rot.swap.mix_ab
  linarith

/-- `h_a ≤ 1 - c_a`. -/
theorem ha_le (s : RowSys p q z x w l v j y ra rb rk A B K) :
    B + K ≤ p * (q + z) * (A * B + B * K + K * A) := by
  have h1 := mul_le_mul_of_nonneg_left s.mix_ab s.hK.le
  have h2 := mul_le_mul_of_nonneg_left s.swap.mix_ab s.hB.le
  obtain rfl : p = 1 - q - z := by linarith [s.sum]
  linarith

/-- `D_k ≤ c_a c_b Q`. -/
theorem K_le (s : RowSys p q z x w l v j y ra rb rk A B K) :
    K ≤ p * q * (A * B + B * K + K * A) := by
  have key : z * K ≤ q * (p * A) * (z * K) + p * (q * B) * (z * K) + z * ((p * A) * (q * B)) := by
    have hda := mul_pos s.hp s.hA
    have hdb := mul_pos s.hq s.hB
    have hdk := mul_pos s.hz s.hK
    have h1 := s.Gk
    have h2 := s.mix_bk
    have h5 := s.swap.mix_ab
    have hp := s.hp
    have hq := s.hq
    have hz := s.hz
    have hs : p = 1 - q - z := by linarith [s.sum]
    clear s
    generalize p * A = a at *
    generalize q * B = b at *
    generalize z * K = k at *
    rcases le_total k a with ha | ha
    · have e1 := mul_le_mul_of_nonneg_right h2 hdk.le
      have e2 := mul_nonneg (mul_nonneg hz.le hdb.le) (sub_nonneg.2 ha)
      have e3 := mul_nonneg (mul_nonneg hq.le hdk.le) (sub_nonneg.2 ha)
      subst hs
      linarith
    · rcases le_total k b with hb | hb
      · have e1 := mul_le_mul_of_nonneg_right h5 hdk.le
        have e2 := mul_nonneg (mul_nonneg hz.le hda.le) (sub_nonneg.2 hb)
        have e3 := mul_nonneg (mul_nonneg hp.le hdk.le) (sub_nonneg.2 hb)
        subst hs
        linarith
      · have e1 := mul_le_mul_of_nonneg_right h1 hdk.le
        have e2 := mul_nonneg hz.le (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb))
        subst hs
        linarith
  refine le_of_mul_le_mul_left ?_ s.hz
  linarith

/-- A cap-type bound `c_k f Q ≤ D_a + D_b` gives `1 + t_k - c_k d_a ≤ (1 - c_k) / f`,
with `t_k = A B / Q`. -/
theorem cap_strong (s : RowSys p q z x w l v j y ra rb rk A B K) {f : ℝ} (hf : 0 < f)
    (hc : z * f * (A * B + B * K + K * A) ≤ A + B) :
    1 + A * B / (A * B + B * K + K * A) - z * (p * A) ≤ (p + q) * (1 / f) := by
  have hQ := s.posQ
  have hA := s.hA
  have hB := s.hB
  have hS : 0 < A + B := by linarith
  have hAB := mul_pos hA hB
  have h1 : z * (A * B + B * K + K * A) / (A + B) ≤ 1 / f := by
    rw [div_le_div_iff₀ hS hf]
    linarith
  have h2 : z * (A * B + B * K + K * A) / (A + B) = z * K + z * (A * B) / (A + B) := by
    field_simp
    ring
  have h3 : A * B / (A * B + B * K + K * A) ≤ (p + q) * (z * (A * B) / (A + B)) := by
    have h := s.rot.ha_le
    have : (p + q) * (z * (A * B) / (A + B)) = (p + q) * z * (A * B) / (A + B) := by ring
    rw [this, div_le_div_iff₀ hQ hS]
    have := mul_le_mul_of_nonneg_left h hAB.le
    linarith
  have h4 := s.mix_ka
  have h5 := mul_le_mul_of_nonneg_left h1 (by linarith [s.hp, s.hq] : (0 : ℝ) ≤ p + q)
  rw [h2] at h5
  have h6 : 1 - z = p + q := by linarith [s.sum]
  rw [h6] at h4
  linarith

/-! ### One failed cap -/

theorem guard_mul (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K) :
    l * (A + K) * (x + q) < q * (K * x) := by
  obtain ⟨hx, -, hl, -⟩ := s.posx
  have h1 := mul_lt_mul_of_pos_left f.fail (mul_pos hl hx)
  have h2 := mul_le_mul_of_nonneg_left f.guard s.hq.le
  linarith

theorem l_mul_lt_q (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K) :
    l * (A + K) < q * K := by
  obtain ⟨hx, -, hl, -⟩ := s.posx
  have h1 := s.guard_mul f
  have h2 := mul_pos (mul_pos hl (add_pos s.hA s.hK)) s.hq
  refine lt_of_mul_lt_mul_left ?_ hx.le
  linarith

theorem l_mul_lt_x (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K) :
    l * (A + K) < x * K := by
  obtain ⟨hx, -, hl, -⟩ := s.posx
  have h1 := s.guard_mul f
  have h2 := mul_pos (mul_pos hl (add_pos s.hA s.hK)) hx
  refine lt_of_mul_lt_mul_left ?_ s.hq.le
  linarith

theorem l_lt_q (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K) :
    l < q := by
  have h1 := s.l_mul_lt_q f
  have h2 := mul_pos s.posx.2.2.1 s.hA
  refine lt_of_mul_lt_mul_right ?_ s.hK.le
  linarith

theorem l_lt_x (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K) :
    l < x := by
  have h1 := s.l_mul_lt_x f
  have h2 := mul_pos s.posx.2.2.1 s.hA
  refine lt_of_mul_lt_mul_right ?_ s.hK.le
  linarith

theorem z_lt_q (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K) :
    z < q := s.hl.trans (s.l_lt_q f)

theorem xl_mul_lt (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K) :
    x * l * (A * B + B * K + K * A) < K := by
  obtain ⟨hx, -, hl, -⟩ := s.posx
  have h1 := f.guard
  have h2 := mul_pos hl (add_pos s.hA s.hK)
  refine lt_of_mul_lt_mul_left ?_ hx.le
  linarith

/-- `x_ab x_ba < c_a c_b`. -/
theorem xl_lt (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K) :
    x * l < p * q :=
  lt_of_mul_lt_mul_right ((s.xl_mul_lt f).trans_le s.K_le) s.posQ.le

theorem x_bound (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    {e : ℝ} (he : 1 ≤ (1 - z) * (z * K) + z * e) :
    x * (A * B + B * K + K * A) < K * ((p + q) * K + e) := by
  have h1 := s.xl_mul_lt f
  have h2 := mul_lt_mul_of_pos_right s.hl (mul_pos s.posx.1 s.posQ)
  have h3 := mul_le_mul_of_nonneg_left he s.hK.le
  have h4 : 1 - z = p + q := by linarith [s.sum]
  rw [h4] at h3
  refine lt_of_mul_lt_mul_left ?_ s.hz.le
  linarith

/-! ### Two failed caps -/

/-- Not two failed caps with the same target. -/
theorem not_target (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    (g : Failed q y v K B A) : False := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have h1 := s.l_mul_lt_q f
  have h2 : v * (K + A) < q * A := s.rot.swap.l_mul_lt_q g
  have e1 : ra * j < 1 := by linarith [s.row_k, mul_pos hy s.hrb]
  have e2 : rk * w < 1 := by linarith [s.row_a, mul_pos hx s.hrb]
  have e3 : ra * q < 1 := by linarith [mul_lt_mul_of_pos_left s.hj s.hra]
  have e4 : rk * q < 1 := by linarith [mul_lt_mul_of_pos_left s.hw s.hrk]
  have t1 := mul_lt_mul_of_pos_left h1 s.hra
  have t2 := mul_lt_mul_of_pos_left h2 s.hrk
  have t3 := mul_lt_mul_of_pos_right e3 s.hK
  have t4 := mul_lt_mul_of_pos_right e4 s.hA
  have t5 : (l * ra + v * rk) * (A + K) = A + K := by rw [s.row_b, one_mul]
  linarith

/-- The order `(k, b, a)` leaves two obstructions. -/
theorem kba_cases (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    (hyx : y ≤ x) (h : Seg y j v l x rb ra B A) :
    y * B ≤ (j - l) * A ∨ EPr y j v l x rb ra B A := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have hlx := s.l_lt_x f
  rcases h with h | h | h | h | h
  · exfalso
    have h1 := s.xl_mul_lt f
    have h2 := mul_le_mul_of_nonneg_right hyx (mul_pos hl s.hA).le
    have h3 : 1 ≤ x * l * A := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 s.posQ.le
    have h5 := mul_lt_mul_of_pos_right h1 s.hA
    linarith [mul_pos s.hA s.hB, mul_pos s.hB s.hK]
  · exfalso
    linarith [mul_pos hx hl, mul_pos hy (sub_pos.2 hlx)]
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    obtain ⟨h1, h2, h3, -⟩ := h
    have h4 : 1 / x < 1 / l := one_div_lt_one_div_of_lt hl hlx
    have h5 := mul_pos h1 (add_pos hv hl)
    have h6 : 0 < 1 / x - 1 / l - l * A := by
      refine pos_of_mul_pos_right (lt_of_lt_of_le h5 h3) ?_
      linarith
    linarith [mul_pos hl s.hA]

/-- In the exception at `r_b - r_a` of the order `(k, b, a)`, `r_a` is smallest. -/
theorem ra_least (s : RowSys p q z x w l v j y ra rb rk A B K)
    (h : EPr y j v l x rb ra B A) : ra < rb ∧ ra < rk := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  obtain ⟨⟨h1, h2, h3, -⟩, -⟩ := h
  have h5 := mul_pos h1 (add_pos hv hl)
  have h6 : 0 < rb - ra - l * A := by
    refine pos_of_mul_pos_right (lt_of_lt_of_le h5 h3) ?_
    linarith
  have h7 : ra < rb := by linarith [mul_pos hl s.hA]
  refine ⟨h7, ?_⟩
  have h8 : 0 < v * (rk - ra) := by
    have e1 := mul_pos (sub_pos.2 h2) s.hra
    have e2 := mul_pos hy (sub_pos.2 h7)
    linarith [s.row_b, s.row_k]
  have := pos_of_mul_pos_right h8 hv.le
  linarith

/-- Not two failed caps `(k, a)`, `(a, b)`. -/
theorem not_chain (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    (g : Failed p j w K A B) (hyx : y ≤ x) (h7 : Rule w j ra rk p z v l)
    (h : Seg y j v l x rb ra B A) : False := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have hzq := s.z_lt_q f
  have hlq := s.l_lt_q f
  have hqp : q < p := s.rot.z_lt_q g
  have hwj : w < j := s.rot.l_lt_x g
  have g1 : w * (K + B) < p * B := s.rot.l_mul_lt_q g
  have g2 : j * w * (K * A + A * B + B * K) < B := s.rot.xl_mul_lt g
  rcases s.kba_cases f hyx h with h | h
  · have hQ := s.posQ
    have e1 : p * B < j * A := by
      linarith [mul_pos hl s.hA, mul_lt_mul_of_pos_right s.hy s.hB]
    have e2 : q * (K + B) < p * B := by
      linarith [mul_lt_mul_of_pos_right s.hw (add_pos s.hK s.hB)]
    have e3 : q * j * (A * B + B * K + K * A) < B := by
      linarith [mul_lt_mul_of_pos_right s.hw (mul_pos hj hQ)]
    have e4 : 1 ≤ z * ((p + q) * K + q * B) := by
      have := s.mix_kb
      have e : 1 - z = p + q := by linarith [s.sum]
      rw [e] at this
      linarith
    have e5 : 0 < (p + q) * K + q * B := by
      linarith [mul_pos (add_pos s.hp s.hq) s.hK, mul_pos s.hq s.hB]
    have e6 : 1 < q * ((p + q) * K + q * B) := by
      linarith [mul_lt_mul_of_pos_right hzq e5]
    have hAB := mul_pos s.hA s.hB
    have f1 := mul_lt_mul_of_pos_right e1 (mul_pos s.hq hQ)
    have f2 := mul_lt_mul_of_pos_right e3 s.hA
    have f3 := mul_lt_mul_of_pos_left e6 hAB
    have f4 := mul_lt_mul_of_pos_left e2 (mul_pos hAB s.hq)
    have f5 := mul_pos (mul_pos s.hp s.hq) (mul_pos s.hB (mul_pos s.hB s.hK))
    linarith
  · have h8 := (s.ra_least h).2
    rcases h7 with h7 | h7 | h7
    · linarith
    · linarith
    · have e1 := mul_lt_mul_of_pos_left s.hv s.hp
      have e2 := mul_lt_mul_of_pos_left hlq s.hz
      have e3 := mul_lt_mul_of_pos_right hzq s.hq
      have e4 := mul_lt_mul_of_pos_right hqp s.hq
      have e5 := mul_lt_mul_of_pos_left hqp s.hp
      linarith

/-! ### A single failed cap: the orders `(k, b, a)` and `(a, k, b)` -/

/-- A lower bound for `Δ` of the order `(k, b, a)`. -/
theorem delta_lower (s : RowSys p q z x w l v j y ra rb rk A B K)
    (cy : q * y * (A * B + B * K + K * A) ≤ A + K)
    (cj : p * j * (A * B + B * K + K * A) ≤ B + K) {f : ℝ} (hf : 0 < f)
    (hc : z * f * (A * B + B * K + K * A) ≤ A + B) :
    (p + q) * (y * B - 1 / f) < p * (y * B - (j - l) * A) := by
  have hQ := s.posQ
  have h1 := s.cap_strong hf hc
  have h2 : q * y * B + p * j * A ≤ 1 + A * B / (A * B + B * K + K * A) := by
    have e : 1 + A * B / (A * B + B * K + K * A)
        = (A * B + B * K + K * A + A * B) / (A * B + B * K + K * A) := by
      rw [add_div, div_self hQ.ne']
    rw [e, le_div_iff₀ hQ]
    have e1 := mul_le_mul_of_nonneg_right cy s.hB.le
    have e2 := mul_le_mul_of_nonneg_right cj s.hA.le
    linarith
  have h3 := mul_lt_mul_of_pos_right s.hl (mul_pos s.hp s.hA)
  linarith

/-- The order `(a, k, b)` has no product. -/
theorem akb_not_P (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    (cy : q * y * (A * B + B * K + K * A) ≤ A + K)
    (cj : p * j * (A * B + B * K + K * A) ≤ B + K)
    (cw : z * w * (A * B + B * K + K * A) ≤ A + B)
    (cv : z * v * (A * B + B * K + K * A) ≤ A + B) (hyx : y < x) (hjz : j ≤ q + z)
    (h : y * B ≤ (j - l) * A ∨ EPr y j v l x rb ra B A) : w * y * B < 1 := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  by_contra hP
  have hP' : 1 / w ≤ y * B := by
    rw [div_le_iff₀ hw]
    linarith
  have hpq := add_pos s.hp s.hq
  rcases h with h | h
  · have h1 := s.delta_lower cy cj hw cw
    have h2 := mul_nonneg hpq.le (sub_nonneg.2 hP')
    have h3 := mul_nonneg s.hp.le (sub_nonneg.2 h)
    linarith
  · have h1 := s.delta_lower cy cj hv cv
    have hab := (s.ra_least h).1
    obtain ⟨⟨k1, k2, k3, -⟩, -⟩ := h
    have hlx := s.l_lt_x f
    -- `x v (r_b - r_a) = v - w + (w l - x v) r_a`
    have e1 : x * v * (rb - ra) = v - w + (w * l - x * v) * ra := by
      linear_combination v * s.row_a - w * s.row_b
    have e2 := mul_pos (mul_pos hx hv) (sub_pos.2 hab)
    have e3 : w * l ≤ x * v := by
      by_contra hh
      have hh' := sub_pos.2 (not_le.mp hh)
      have t1 : l * ra < 1 := by linarith [s.row_b, mul_pos hv s.hrk]
      have t2 := mul_lt_mul_of_pos_left t1 hh'
      have t3 := mul_pos hl e2
      rw [e1] at t3
      have t4 := mul_pos hv (sub_pos.2 hlx)
      linarith
    have e4 : x * v * (rb - ra) ≤ v - w := by
      linarith [mul_nonneg (sub_nonneg.2 e3) s.hra.le]
    have hvw : w < v := by linarith
    have e5 : y + j - v - l < y := by linarith [s.hl, s.hw]
    have hlA := mul_pos hl s.hA
    have hlv := add_pos hv hl
    have hba := sub_pos.2 hab
    have e6 : (y * B - (j - l) * A) * (v + l) < x * (rb - ra) := by
      have t1 := mul_pos (sub_pos.2 k2) hlA
      have t2 := mul_lt_mul_of_pos_right e5 hba
      have t3 := mul_lt_mul_of_pos_right hyx hba
      linarith
    have e7 : x * (rb - ra) ≤ 1 - w / v := by
      have : 1 - w / v = (v - w) / v := by field_simp
      rw [this, le_div_iff₀ hv]
      linarith
    have t0 : 0 ≤ 1 / w - 1 / v := by
      have := one_div_le_one_div_of_le hw hvw.le
      linarith
    have e8 : 1 - w / v ≤ (1 / w - 1 / v) * (v + l) := by
      have t1 : 1 - w / v = (1 / w - 1 / v) * w := by field_simp
      rw [t1]
      exact mul_le_mul_of_nonneg_left (by linarith) t0
    have e9 : y * B - (j - l) * A < 1 / w - 1 / v :=
      lt_of_mul_lt_mul_right (by linarith) hlv.le
    have t1 := mul_lt_mul_of_pos_left e9 s.hp
    have t2 := mul_nonneg hpq.le (sub_nonneg.2 hP')
    have t3 := mul_nonneg s.hq.le t0
    linarith

theorem ly_lt (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    (hyx : y < x) : l * y < j * v := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have h1 := s.xl_lt f
  have h2 := mul_lt_mul_of_pos_left hyx hl
  have h3 := mul_lt_mul_of_pos_right s.hj hv
  have h4 := mul_lt_mul_of_pos_left s.hv s.hq
  linarith

theorem l_lt_j (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K) :
    l < j := (s.l_lt_q f).trans s.hj

/-- Both endpoint values of the order `(a, k, b)` are at most `(1 - l / j) / v`. -/
theorem end_rec (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    (hyx : y < x) : 1 / v - 1 / y < (j - l) / (j * v) := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have h := s.ly_lt f hyx
  have e : (j - l) / (j * v) - (1 / v - 1 / y) = (j * v - l * y) / (j * v * y) := by
    field_simp
    ring
  have := div_pos (sub_pos.2 h) (mul_pos (mul_pos hj hv) hy)
  linarith

theorem end_r (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    (hyx : y < x) : rk - rb < (j - l) / (j * v) := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have h := mul_pos (sub_pos.2 (s.ly_lt f hyx)) s.hrb
  rw [lt_div_iff₀ (mul_pos hj hv)]
  have e : (rk - rb) * (j * v) = j - l - (j * v - l * y) * rb := by
    linear_combination j * s.row_b - l * s.row_k
  linarith

/-- The order `(a, k, b)` has no `1 / x_bk ≥ 1 / x_ak + 1 / x_kb`. -/
theorem akb_not_G (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    (hyx : y < x) : ¬ v * y ≤ w * (y - v) := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  intro h
  have h1 := s.end_rec f hyx
  have h2 : (j - l) / (j * v) < 1 / w := by
    rw [div_lt_div_iff₀ (mul_pos hj hv) hw]
    have a1 : ra * j < 1 := by linarith [s.row_k, mul_pos hy s.hrb]
    have a2 : rk * w < 1 := by linarith [s.row_a, mul_pos hx s.hrb]
    have a3 := mul_lt_mul_of_pos_left a1 (mul_pos hl hw)
    have a4 := mul_lt_mul_of_pos_left a2 (mul_pos hv hj)
    have a5 : (l * ra + v * rk) * (j * w) = j * w := by rw [s.row_b, one_mul]
    linarith
  have h3 : 1 / w ≤ 1 / v - 1 / y := by
    have e : 1 / v - 1 / y = (y - v) / (v * y) := by field_simp
    rw [e, div_le_div_iff₀ hw (mul_pos hv hy)]
    linarith
  linarith

/-- In the exception of the order `(k, b, a)`: `x_ab - x_kb < x_ka - x_ak`. -/
theorem EPr_diff (s : RowSys p q z x w l v j y ra rb rk A B K) (hyx : y < x)
    (h : EPr y j v l x rb ra B A) : x - y < j - w := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  obtain ⟨h1, h2⟩ := s.ra_least h
  have e1 := mul_pos (sub_pos.2 hyx) s.hrb
  have e2 := mul_lt_mul_of_pos_left h2 hw
  have e3 : (x - y) * rb < (j - w) * ra := by linarith [s.row_a, s.row_k]
  have e4 : 0 < j - w := pos_of_mul_pos_left (e1.trans e3) s.hra.le
  have e5 := mul_lt_mul_of_pos_left h1 e4
  exact lt_of_mul_lt_mul_right (e3.trans e5) s.hrb.le

/-- The order `(a, k, b)` has no `Δ ≤ 0`. -/
theorem akb_not_F (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    (hyx : y < x) (hjz : j ≤ q + z)
    (h : y * B ≤ (j - l) * A ∨ EPr y j v l x rb ra B A) : ¬ w * K ≤ (x - y) * B := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  intro hF
  have hA := s.hA
  have hB := s.hB
  have hK := s.hK
  have h1 := s.x_bound f s.mix_ka
  have h2 : p * B + q * K < x * B := by
    linarith [mul_lt_mul_of_pos_right s.hw hK, mul_lt_mul_of_pos_right s.hy hB]
  have h3 := mul_lt_mul_of_pos_right h2 s.posQ
  have h4 := mul_lt_mul_of_pos_right h1 hB
  have h5 : p * (A * B * B) + p * (B * B * K) + q * (A * B * K) + q * (K * K * A)
      < p * (K * K * B) := by linarith
  have t1 := mul_pos s.hp (mul_pos (mul_pos hA hB) hB)
  have t2 := mul_pos s.hp (mul_pos (mul_pos hB hB) hK)
  have t3 := mul_pos s.hq (mul_pos (mul_pos hA hB) hK)
  have t4 := mul_pos s.hq (mul_pos (mul_pos hK hK) hA)
  have hqA : q * A < p * B := by
    refine lt_of_mul_lt_mul_right (a := K * K) ?_ (mul_pos hK hK).le
    linarith
  have hBK : B < K := by
    refine lt_of_mul_lt_mul_left (a := p * (B * K)) ?_ (mul_pos s.hp (mul_pos hB hK)).le
    linarith
  rcases h with h | h
  · have t1 : j - l < q := by linarith [s.hl]
    linarith [mul_lt_mul_of_pos_right t1 hA, mul_lt_mul_of_pos_right s.hy hB]
  · have t1 := s.EPr_diff hyx h
    have t2 : x - y < z := by linarith [s.hw]
    have t3 := mul_lt_mul_of_pos_right t2 hB
    have t4 := mul_lt_mul_of_pos_left hBK s.hz
    have t5 := mul_lt_mul_of_pos_right ((s.z_lt_q f).trans s.hw) hK
    linarith

/-- The one configuration that two segment orders leave. -/
theorem two_orders (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    (cy : q * y * (A * B + B * K + K * A) ≤ A + K)
    (cj : p * j * (A * B + B * K + K * A) ≤ B + K)
    (cw : z * w * (A * B + B * K + K * A) ≤ A + B)
    (cv : z * v * (A * B + B * K + K * A) ≤ A + B) (hyx : y < x) (hjz : j ≤ q + z)
    (kba : Seg y j v l x rb ra B A) (akb : Seg w x j y v rk rb K B) :
    y * B ≤ (j - l) * A ∧ (EPr w x j y v rk rb K B ∨ EPy w x j y v K B) := by
  have h := s.kba_cases f hyx.le kba
  have hE : EPr w x j y v rk rb K B ∨ EPy w x j y v K B := by
    rcases akb with g | g | g | g | g
    · exact absurd g (not_le.2 (s.akb_not_P f cy cj cw cv hyx hjz h))
    · exact absurd g (s.akb_not_G f hyx)
    · exact absurd g (s.akb_not_F f hyx hjz h)
    · exact Or.inl g
    · exact Or.inr g
  refine ⟨h.resolve_right fun h => ?_, hE⟩
  have h1 := s.EPr_diff hyx h
  have h2 : j + y < w + x := by
    rcases hE with g | g
    · exact g.1.2.1
    · exact g.2.1
  linarith

/-- `x_kb > c_b`. -/
theorem q_lt_y (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    (h7 : Rule l x rb ra q p j y)
    (hE : EPr w x j y v rk rb K B ∨ EPy w x j y v K B) : q < y := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have hlx := s.l_lt_x f
  have hyB := mul_pos hy s.hB
  rcases h7 with h | h | h
  · linarith
  · have hvw : w < v := by
      have e1 := mul_lt_mul_of_pos_right hlx s.hrb
      have e2 := mul_lt_mul_of_pos_left h hl
      have e3 : 0 < (v - w) * rk := by linarith [s.row_a, s.row_b]
      have := pos_of_mul_pos_left e3 s.hrk.le
      linarith
    rcases hE with g | g
    · linarith [(s.rot.rot.ra_least g).2]
    · obtain ⟨h1, h2, h3, -⟩ := g
      have h6 : 0 < 1 / v - 1 / y - y * B := by
        refine pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos h1 (add_pos hj hy)) h3) ?_
        linarith
      have h8 : v < y := lt_of_one_div_lt_one_div hy (by linarith)
      linarith [s.hw]
  · rcases le_total p q with hpq | hpq
    · by_contra hh
      have e1 := mul_lt_mul_of_pos_left s.hj s.hq
      have e2 := mul_le_mul hpq (not_lt.mp hh) hy.le s.hq.le
      linarith
    · exact lt_of_le_of_lt hpq s.hy

/-! ### The order `(b, k, a)` and the end -/

/-- `x_ka - x_ba ≤ c_b D_a x_ka x_bk`. -/
theorem end_bound (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    (hjz : j ≤ q + z) (hvp : v ≤ p + q) (hyq : q < y) (hAB : B < A) (hpB : p * B < q * A)
    (bka : Seg v l y j w rk ra K A) : (j - l) / (j * v) ≤ q * A := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have hA := s.hA
  have hlj := sub_pos.2 (s.l_lt_j f)
  have hjlq : j - l < q := by linarith [s.hl]
  have hzq := s.z_lt_q f
  rw [div_le_iff₀ (mul_pos hj hv)]
  -- it suffices to bound `(j - l) ((p + z) B + p A)`
  have red : (j - l) * ((p + z) * B + p * A) ≤ A * (v * j) → j - l ≤ q * A * (j * v) := by
    intro h
    have h1 := s.mix_ba
    have e : 1 - q = p + z := by linarith [s.sum]
    rw [e] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hlj.le
    have h3 := mul_le_mul_of_nonneg_left h s.hq.le
    linarith
  have ep : y + j < v + l → j - l ≤ q * A * (j * v) := by
    intro h
    refine red ?_
    have e1 : (j - l) * (j + y) + l * y < v * j := by
      linarith [mul_lt_mul_of_pos_right h hj]
    have e2 : (j - l) * z < l * y := by
      have t1 := mul_lt_mul_of_pos_right hjlq s.hz
      have t2 := mul_lt_mul_of_pos_left hyq hl
      have t3 := mul_lt_mul_of_pos_right s.hl s.hq
      linarith
    have e3 : (j - l) * (q + p + z) < v * j := by
      have := mul_lt_mul_of_pos_left (add_lt_add s.hj s.hy) hlj
      linarith
    have e4 : (p + z) * B + p * A ≤ (q + p + z) * A := by
      linarith [mul_lt_mul_of_pos_left hAB s.hz]
    have e5 := mul_le_mul_of_nonneg_left e4 hlj.le
    have e6 := mul_lt_mul_of_pos_right e3 hA
    linarith
  rcases bka with h | h | h | h | h
  · have := mul_le_mul_of_nonneg_left h s.hq.le
    linarith
  · refine red ?_
    have e1 : (j - l) * (v + j) < v * j := by
      have := mul_lt_mul_of_pos_right (hjlq.trans s.hw) (add_pos hv hj)
      linarith
    have e2 : q * (p + z) < j * p := by
      have t1 := mul_lt_mul_of_pos_right s.hw (add_pos hv hj)
      have t2 := mul_nonneg (sub_pos.2 s.hj).le (sub_nonneg.2 hvp)
      have t3 := mul_lt_mul_of_pos_left hzq s.hq
      linarith
    have e3 : (p + z) * B ≤ j * A := by
      refine le_of_mul_le_mul_left ?_ s.hp
      have t1 := mul_lt_mul_of_pos_left hpB (add_pos s.hp s.hz)
      have t2 := mul_lt_mul_of_pos_right e2 hA
      linarith
    have e4 : (p + z) * B + p * A ≤ (v + j) * A := by
      linarith [mul_lt_mul_of_pos_right s.hv hA]
    have e5 := mul_le_mul_of_nonneg_left e4 hlj.le
    have e6 := mul_lt_mul_of_pos_right e1 hA
    linarith
  · exfalso
    linarith [mul_pos hv s.hK, mul_pos hlj hA]
  · exact ep h.1.2.1
  · exact ep h.2.1

/-- The endpoint inequality of the order `(a, k, b)` is impossible. -/
theorem end_false (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    (hyx : y < x) (hyq : q < y) (hpB : p * B < q * A) (hyB : y * B < q * A)
    (h2 : (w * K - (x - y) * B) * (j + y) ≤ (w + x - j - y) * (q * A - y * B)) : False := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have hA := s.hA
  have hB := s.hB
  have hK := s.hK
  have hjy := add_pos hj hy
  have e0 : x * (A + B) < (p + q) * K + q * B := by
    have t := s.x_bound f s.mix_kb
    refine lt_of_mul_lt_mul_left (a := K) ?_ hK.le
    linarith [mul_pos hx (mul_pos hA hB)]
  have e61 : (x - y) * (A + B) < (p + q) * K := by
    linarith [mul_lt_mul_of_pos_right hyq hB, mul_pos hy hA]
  have e62 : q * A - y * B < (j + y) * K := by
    have t1 := mul_lt_mul_of_pos_right (hyq.trans hyx) hA
    have t2 := mul_lt_mul_of_pos_right (hyq.trans hyx) hB
    have t3 := mul_lt_mul_of_pos_right (add_lt_add s.hj s.hy) hK
    linarith [mul_pos hy hB]
  have e63 : q * K * (j + y) < (x - y) * (j * B + q * A) := by
    rcases le_total w j with hwj | hwj
    · have t1 := mul_nonneg (sub_nonneg.2 hwj) (sub_pos.2 hyB).le
      have t2 := mul_lt_mul_of_pos_right s.hw (mul_pos hK hjy)
      linarith
    · have t1 := mul_le_mul_of_nonneg_left e62.le (sub_nonneg.2 hwj)
      have t2 := mul_lt_mul_of_pos_right s.hj (mul_pos hK hjy)
      linarith
  have hAB := add_pos hA hB
  have hJ : 0 < j * B + q * A := by linarith [mul_pos hj hB, mul_pos s.hq hA]
  have e64 : q * (A + B) * (j + y) < (p + q) * (j * B + q * A) := by
    refine lt_of_mul_lt_mul_left (a := K) ?_ hK.le
    have t1 := mul_lt_mul_of_pos_right e63 hAB
    have t2 := mul_lt_mul_of_pos_right e61 hJ
    linarith
  have t1 := mul_pos (sub_pos.2 hpB) (sub_pos.2 s.hj)
  have t2 := mul_pos (mul_pos s.hq hAB) (sub_pos.2 s.hy)
  linarith

/-- A single failed cap is impossible. -/
theorem not_single (s : RowSys p q z x w l v j y ra rb rk A B K) (f : Failed q x l A B K)
    (cy : q * y * (A * B + B * K + K * A) ≤ A + K)
    (cj : p * j * (A * B + B * K + K * A) ≤ B + K)
    (cw : z * w * (A * B + B * K + K * A) ≤ A + B)
    (cv : z * v * (A * B + B * K + K * A) ≤ A + B)
    (h7 : Rule l x rb ra q p j y)
    (kba : Seg y j v l x rb ra B A) (akb : Seg w x j y v rk rb K B)
    (bka : Seg v l y j w rk ra K A) : False := by
  have hQ := s.posQ
  have hyx : y < x := by
    refine lt_of_mul_lt_mul_left (a := q * (A * B + B * K + K * A)) ?_ (mul_pos s.hq hQ).le
    linarith [f.fail]
  have hjz : j ≤ q + z := by
    refine le_of_mul_le_mul_left (a := p * (A * B + B * K + K * A)) ?_ (mul_pos s.hp hQ)
    linarith [s.ha_le]
  have hvp : v ≤ p + q := by
    refine le_of_mul_le_mul_left (a := z * (A * B + B * K + K * A)) ?_ (mul_pos s.hz hQ)
    linarith [s.rot.ha_le]
  obtain ⟨hF, hE⟩ := s.two_orders f cy cj cw cv hyx hjz kba akb
  have hyq := s.q_lt_y f h7 hE
  have hyB : y * B < q * A := by
    have t1 : j - l < q := by linarith [s.hl]
    linarith [mul_lt_mul_of_pos_right t1 s.hA]
  have hpB : p * B < q * A := by linarith [mul_lt_mul_of_pos_right s.hy s.hB]
  have hAB : B < A := by
    refine lt_of_mul_lt_mul_left (a := q) ?_ s.hq.le
    linarith [mul_lt_mul_of_pos_right hyq s.hB]
  have hU := s.end_bound f hjz hvp hyq hAB hpB bka
  have fin : ∀ {t : ℝ}, EndBad w x j y K B t → t < (j - l) / (j * v) → False := by
    intro t g ht
    obtain ⟨-, g2, g3, -⟩ := g
    refine s.end_false f hyx hyq hpB hyB (g3.trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rcases hE with g | g
  · exact fin g.1 (s.end_r f hyx)
  · exact fin g (s.end_rec f hyx)

end RowSys

/-- One cap from the cap-or-guard alternatives, two instances of the rule and three failing
segments. -/
theorem cap_ab (s : RowSys p q z x w l v j y ra rb rk A B K)
    (gab : CapOrGuard q x l A B K) (gkb : CapOrGuard q y v K B A)
    (gak : CapOrGuard z w j A K B) (gbk : CapOrGuard z v y B K A)
    (gka : CapOrGuard p j w K A B)
    (rba : Rule l x rb ra q p j y) (rak : Rule w j ra rk p z v l)
    (kba : Seg y j v l x rb ra B A) (akb : Seg w x j y v rk rb K B)
    (bka : Seg v l y j w rk ra K A) :
    q * x * (A * B + B * K + K * A) ≤ A + K := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  refine (gab.cap_or_failed hx).resolve_right fun f => ?_
  have cy := (gkb.cap_or_failed hy).resolve_right fun g => s.not_target f g
  have cw := (gak.cap_or_failed hw).resolve_right fun g =>
    lt_asymm (s.z_lt_q f) (s.swap.z_lt_q g)
  have hyx : y ≤ x := by
    refine le_of_mul_le_mul_left (a := q * (A * B + B * K + K * A)) ?_ (mul_pos s.hq s.posQ)
    linarith [f.fail]
  have cj := (gka.cap_or_failed hj).resolve_right fun g => s.not_chain f g hyx rak kba
  have cv := (gbk.cap_or_failed hv).resolve_right fun g => by
    have hwv : w ≤ v := by
      refine le_of_mul_le_mul_left (a := z * (A * B + B * K + K * A)) ?_ (mul_pos s.hz s.posQ)
      linarith [g.fail]
    exact s.rot.rot.not_chain g f hwv rba akb
  exact s.not_single f (by linarith) (by linarith) (by linarith) (by linarith) rba kba akb bka

/-- All rules: the rows, the cap or the guard for each pair, the rule for each pair, and the six
failing segments. -/
structure GuardSys (p q z x w l v j y ra rb rk A B K : ℝ) : Prop where
  rows : RowSys p q z x w l v j y ra rb rk A B K
  gab : CapOrGuard q x l A B K
  gkb : CapOrGuard q y v K B A
  gak : CapOrGuard z w j A K B
  gbk : CapOrGuard z v y B K A
  gba : CapOrGuard p l x B A K
  gka : CapOrGuard p j w K A B
  rab : Rule x l ra rb p q y j
  rba : Rule l x rb ra q p j y
  rak : Rule w j ra rk p z v l
  rka : Rule j w rk ra z p l v
  rbk : Rule v y rb rk q z w x
  rkb : Rule y v rk rb z q x w
  seg : SixSeg x w l v j y ra rb rk A B K

namespace GuardSys

theorem rot (s : GuardSys p q z x w l v j y ra rb rk A B K) :
    GuardSys z p q j y w x v l rk ra rb K A B :=
  ⟨s.rows.rot, s.gka, s.gba, s.gkb, s.gab, s.gak, s.gbk, s.rka, s.rak, s.rkb, s.rbk, s.rab,
    s.rba, s.seg.rot⟩

theorem swap (s : GuardSys p q z x w l v j y ra rb rk A B K) :
    GuardSys p z q w x j y l v ra rk rb A K B :=
  ⟨s.rows.swap, s.gak, s.gbk, s.gab, s.gkb, s.gka, s.gba, s.rak, s.rka, s.rab, s.rba, s.rkb,
    s.rbk, s.seg.swap⟩

theorem cap (s : GuardSys p q z x w l v j y ra rb rk A B K) :
    q * x * (A * B + B * K + K * A) ≤ A + K :=
  cap_ab s.rows s.gab s.gkb s.gak s.gbk s.gka s.rba s.rak s.seg.kba s.seg.akb s.seg.bka

/-- All six caps hold. -/
theorem capSys (s : GuardSys p q z x w l v j y ra rb rk A B K) :
    CapSys p q z x w l v j y ra rb rk A B K where
  hp := s.rows.hp
  hq := s.rows.hq
  hz := s.rows.hz
  sum := s.rows.sum
  hra := s.rows.hra
  hrb := s.rows.hrb
  hrk := s.rows.hrk
  hA := s.rows.hA
  hB := s.rows.hB
  hK := s.rows.hK
  row_a := s.rows.row_a
  row_b := s.rows.row_b
  row_k := s.rows.row_k
  hx := s.rows.hx
  hw := s.rows.hw
  hl := s.rows.hl
  hv := s.rows.hv
  hj := s.rows.hj
  hy := s.rows.hy
  cap_x := s.cap
  cap_y := by linarith [s.rot.swap.cap]
  cap_w := by linarith [s.swap.cap]
  cap_v := by linarith [s.rot.rot.cap]
  cap_l := by linarith [s.rot.rot.swap.cap]
  cap_j := by linarith [s.rot.cap]
  Ga := s.rows.Ga
  Gb := s.rows.Gb
  Gk := s.rows.Gk

/-- All six products hold. -/
theorem six_products (s : GuardSys p q z x w l v j y ra rb rk A B K) :
    1 ≤ x * v * K ∧ 1 ≤ j * x * B ∧ 1 ≤ v * j * A ∧
      1 ≤ w * y * B ∧ 1 ≤ l * w * K ∧ 1 ≤ y * l * A :=
  s.capSys.six s.seg

end GuardSys

/-- The six segments, from the form that the geometry supplies. -/
theorem RowSys.sixSeg (s : RowSys p q z x w l v j y ra rb rk A B K)
    (h1 : SegNoView x w l v y rb rk B K) (h2 : SegNoView j y w x l ra rb A B)
    (h3 : SegNoView v l y j w rk ra K A) (h4 : SegNoView w x j y v rk rb K B)
    (h5 : SegNoView l v x w j ra rk A K) (h6 : SegNoView y j v l x rb ra B A) :
    SixSeg x w l v j y ra rb rk A B K := by
  obtain ⟨hx, hw, hl, hv, hj, hy⟩ := s.posx
  have e1 := mul_pos hw s.hrk
  have e2 := mul_pos hx s.hrb
  have e3 := mul_pos hl s.hra
  have e4 := mul_pos hv s.hrk
  have e5 := mul_pos hj s.hra
  have e6 := mul_pos hy s.hrb
  exact ⟨h1.seg hx hl hv hy s.hrk (by linarith [s.row_a]),
    h2.seg hj hw hx hl s.hrb (by linarith [s.row_k]),
    h3.seg hv hy hj hw s.hra (by linarith [s.row_b]),
    h4.seg hw hj hy hv s.hrb (by linarith [s.row_a]),
    h5.seg hl hx hw hj s.hrk (by linarith [s.row_b]),
    h6.seg hy hv hl hx s.hra (by linarith [s.row_k])⟩

/-- The hypotheses hold together: the symmetric point. -/
theorem guardSys_symmetric :
    GuardSys (1 / 3) (1 / 3) (1 / 3) (7 / 12) (7 / 12) (7 / 12) (7 / 12) (7 / 12) (7 / 12)
      (6 / 7) (6 / 7) (6 / 7) 3 3 3 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_,
    Or.inr (Or.inr ?_), Or.inr (Or.inr ?_), Or.inr (Or.inr ?_), Or.inr (Or.inr ?_),
    Or.inr (Or.inr ?_), Or.inr (Or.inr ?_),
    ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_⟩⟩ <;> norm_num

end MinimalityExtra.FailedCap
