module

public import MinimalityExtra.PentagonalBipyramid.CornerInsideCover

/-!
# The corner case, corner inside the far wall: soundness of the test of the cover
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.LowFGap.Cover

/-- `a` (in units of `2⁻²⁴`) is a lower bound of `x`. -/
def L (a : ℕ) (x : ℝ) : Prop := (a : ℝ) ≤ 16777216 * x
/-- `a` (in units of `2⁻²⁴`) is an upper bound of `x`, and `x ≥ 0`. -/
def U (a : ℕ) (x : ℝ) : Prop := 0 ≤ x ∧ 16777216 * x ≤ a

section arith
variable {a b : ℕ} {x y : ℝ}

theorem L.pos (h : L a x) : 0 ≤ x := by
  have : (0:ℝ) ≤ a := Nat.cast_nonneg a
  unfold L at h; linarith

theorem L.mono (h : L a x) (k : x ≤ y) : L a y := by unfold L at *; linarith
theorem U.mono (h : U a x) (y0 : 0 ≤ y) (k : y ≤ x) : U a y := ⟨y0, by have := h.2; linarith⟩
theorem L.le (h : L a x) : (a : ℝ) / 16777216 ≤ x := by unfold L at h; linarith
theorem U.le (h : U a x) : x ≤ (a : ℝ) / 16777216 := by have := h.2; linarith
theorem L_self (a : ℕ) : L a ((a : ℝ) / 16777216) := by unfold L; linarith
theorem U_self (a : ℕ) : U a ((a : ℝ) / 16777216) := ⟨by positivity, by linarith⟩
theorem L_zero (h : 0 ≤ x) : L 0 x := by unfold L; push_cast; linarith
theorem L_one : L 16777216 1 := by unfold L; norm_num
theorem U_one : U 16777216 1 := ⟨by norm_num, by norm_num⟩

theorem L_add (h : L a x) (k : L b y) : L (Nat.add a b) (x + y) := by
  unfold L at *; rw [Nat.add_eq]; push_cast; linarith
theorem U_add (h : U a x) (k : U b y) : U (Nat.add a b) (x + y) := by
  refine ⟨add_nonneg h.1 k.1, ?_⟩
  have := h.2; have := k.2
  rw [Nat.add_eq]; push_cast; linarith

theorem sub_cast (a b : ℕ) : ((Nat.sub a b : ℕ) : ℝ) = max 0 ((a : ℝ) - b) := by
  rw [Nat.sub_eq]
  rcases le_total a b with h | h
  · have : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, max_eq_left (by linarith)]; simp
  · have : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_right (by linarith)]

theorem L_subMax (h : L a x) (k : U b y) : L (Nat.sub a b) (max 0 (x - y)) := by
  have := k.2
  unfold L at *
  rw [sub_cast]
  refine max_le (by have := le_max_left 0 (x - y); linarith) ?_
  have := le_max_right 0 (x - y); linarith
theorem L_sub (h : L a x) (k : U b y) (p : 0 ≤ x - y) : L (Nat.sub a b) (x - y) := by
  have := L_subMax h k
  rwa [max_eq_right p] at this
theorem U_subMax (h : U a x) (k : L b y) : U (Nat.sub a b) (max 0 (x - y)) := by
  have := h.2
  unfold L at k
  refine ⟨le_max_left _ _, ?_⟩
  rw [sub_cast]
  rcases max_cases 0 (x - y) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · have := le_max_left 0 ((a : ℝ) - b); linarith
  · have := le_max_right 0 ((a : ℝ) - b); linarith
theorem U_sub (h : U a x) (k : L b y) (p : 0 ≤ x - y) : U (Nat.sub a b) (x - y) := by
  have := U_subMax h k
  rwa [max_eq_right p] at this

theorem div_lower (m d : ℕ) : ((Nat.div m d : ℕ) : ℝ) ≤ (m : ℝ) / d := Nat.cast_div_le
theorem div_upper {m d : ℕ} (d0 : 0 < d) : (m : ℝ) / d ≤ ((Nat.succ (Nat.div m d) : ℕ) : ℝ) := by
  have d1 : (0:ℝ) < d := by exact_mod_cast d0
  rw [div_le_iff₀ d1]
  have : m < (m / d + 1) * d := by rw [mul_comm]; exact Nat.lt_mul_div_succ m d0
  exact_mod_cast this.le

theorem L_mL (h : L a x) (k : L b y) : L (mL a b) (x * y) := by
  have h1 := div_lower (Nat.mul a b) 16777216
  have h2 : (a : ℝ) * b ≤ (16777216 * x) * (16777216 * y) :=
    mul_le_mul h k (Nat.cast_nonneg b) (by have := h.pos; positivity)
  rw [Nat.mul_eq] at h1
  push_cast at h1
  unfold L mL
  rw [Nat.mul_eq]
  linarith
theorem U_mU (h : U a x) (k : U b y) : U (mU a b) (x * y) := by
  refine ⟨mul_nonneg h.1 k.1, ?_⟩
  have h1 := div_upper (m := Nat.mul a b) (d := 16777216) (by norm_num)
  have h2 : (16777216 * x) * (16777216 * y) ≤ (a : ℝ) * b :=
    mul_le_mul h.2 k.2 (by have := k.1; positivity) (Nat.cast_nonneg a)
  rw [Nat.mul_eq] at h1
  push_cast at h1
  unfold mU
  rw [Nat.mul_eq]
  push_cast
  linarith
theorem L_dL (h : L a x) (k : U b y) (y0 : 0 < y) : L (dL a b) (x / y) := by
  have h1 := div_lower (Nat.mul a 16777216) b
  have b0 : (0:ℝ) < b := by have := k.2; linarith
  rw [Nat.mul_eq] at h1
  push_cast at h1
  unfold L dL
  rw [Nat.mul_eq]
  refine h1.trans ?_
  rw [div_le_iff₀ b0, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ y0]
  have h2 : (a : ℝ) * (16777216 * y) ≤ (16777216 * x) * b :=
    mul_le_mul h k.2 (by positivity) (by have := h.pos; positivity)
  linarith
theorem U_dU (h : U a x) (k : L b y) (b0 : 0 < b) : U (dU a b) (x / y) := by
  have b1 : (0:ℝ) < b := by exact_mod_cast b0
  have y0 : 0 < y := by unfold L at k; linarith
  refine ⟨div_nonneg h.1 y0.le, ?_⟩
  have h1 := div_upper (m := Nat.mul a 16777216) b0
  rw [Nat.mul_eq] at h1
  push_cast at h1
  unfold dU
  rw [Nat.mul_eq]
  push_cast
  refine le_trans ?_ h1
  rw [le_div_iff₀ b1, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ y0]
  have h2 : (16777216 * x) * (b : ℝ) ≤ a * (16777216 * y) :=
    mul_le_mul h.2 k (Nat.cast_nonneg b) (Nat.cast_nonneg a)
  linarith

theorem cond_cases {α : Type*} {P : α → Prop} (c : Bool) {u v : α} (h : c = true → P u) (k : c = false → P v) :
    P (bif c then u else v) := by
  cases c
  · exact k rfl
  · exact h rfl

theorem L_mx (h : L a x) (k : L b x) : L (mx a b) x := cond_cases (P := fun c => L c x) _ (fun _ => k) (fun _ => h)
theorem U_mn (h : U a x) (k : U b x) : U (mn a b) x := cond_cases (P := fun c => U c x) _ (fun _ => h) (fun _ => k)

theorem lt_of_blt (h : Nat.blt a b = true) (k : U a x) (l : L b y) : x < y := by
  have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.le_of_ble_eq_true h
  have := k.2
  unfold L at l; linarith
theorem le_of_ble (h : Nat.ble a b = true) (k : U a x) (l : L b y) : x ≤ y := by
  have h1 : (a : ℝ) ≤ b := by exact_mod_cast Nat.le_of_ble_eq_true h
  have := k.2
  unfold L at l; linarith
theorem of_ble (h : Nat.ble a b = true) : (a : ℝ) ≤ b := by exact_mod_cast Nat.le_of_ble_eq_true h
end arith

theorem both_true {u v : Bool} (h : cond u v false = true) : u = true ∧ v = true := by
  cases u
  · cases h
  · exact ⟨rfl, h⟩

theorem U_zero_le {a : ℕ} {x : ℝ} (h : U a x) (e : Nat.ble a 0 = true) : x ≤ 0 := by
  have := of_ble e; have := h.2; push_cast at *; linarith
theorem pos_of_blt {a : ℕ} (h : Nat.blt 0 a = true) : 0 < a := Nat.le_of_ble_eq_true h
theorem pos_of_ble_false {a : ℕ} (h : Nat.ble a 0 = false) : 0 < a := by
  rcases Nat.eq_zero_or_pos a with e | e
  · rw [e] at h; cases h
  · exact e
/-- A positive lower bound of `max 0 x` is a lower bound of `x`. -/
theorem L_of_max {a : ℕ} {x : ℝ} (h : L a (max 0 x)) (a0 : 0 < a) : L a x := by
  have a1 : (0:ℝ) < a := by exact_mod_cast a0
  unfold L at *
  rcases max_cases 0 x with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h
  · linarith
  · exact h
theorem L_max_pos {a : ℕ} {x : ℝ} (h : L a x) (a0 : 0 < a) : 0 < x := by
  have a1 : (0:ℝ) < a := by exact_mod_cast a0
  unfold L at h; linarith

/-! ## The facts used -/

/-- The facts about one solution of `Gap` that the tests use, in the letters `n = y / x`, `t = s / x`, `P = p / (x u)`, `κ = k / x`,
`w = c g / (s u)`, `σ = s (1 + u)`. -/
structure Pt (x y s u p g e J c n t P κ w σ Y V R : ℝ) : Prop where
  hJ : J = 1 - x
  hc : c = 1 - y
  hy : y = x * n
  hs : s = x * t
  hp : p = u * (x * P)
  hσ : σ = s * (1 + u)
  x0 : 0 < x
  n0 : 0 < n
  t0 : 0 < t
  u0 : 0 < u
  P0 : 0 < P
  g0 : 0 < g
  e0 : 0 < e
  J0 : 0 < J
  c0 : 0 < c
  w0 : 0 < w
  Y0 : 0 ≤ Y
  n1 : n ≤ 1
  s1 : s < 1
  σ1 : σ < 1
  xy : x + y ≤ 1
  pc : p ≤ c * y
  cs : c * s < 1
  ct : c * t < 1
  r1 : x * (1 - c * t) ≤ u * (J + c * s)
  r1' : y * (1 - c * s) ≤ u * (J + c * s)
  D0 : 0 < J ^ 2 - x * c * s
  r2 : c * (J + c * s) ≤ P * (J ^ 2 - x * c * s)
  re : e * (1 - c * σ) ≤ J * σ
  N0 : 0 < J + c * (e - g)
  r5 : P * (c * (1 - s) / (n * (J + c * (e - g))) - x * x * ((1 - n) / c)) + J ≤ w
  hκ : κ = 1 - (c - p) * t
  κn : 0 < κ - n
  hV : V = c * (1 - (x + y)) + x * κ * (2 - (x + (y + y)) + x * κ) + u * (x * κ * (2 - (x + (y + y)) + x * κ) - c * (x + y)) - p
  V0 : 0 < V
  r6 : u * w * (c * (1 - σ) - t * V) ≤ (κ - n) * V
  hg : c * g = s * (u * w)
  gJ : c * g ≤ J
  hY : Y = e + g + s * (x * (1 - n)) * (p + c * u) / c / c
  hR : R = ((J * (1 + p * t) + s * c) * (1 - σ + Y) + (J * (1 + p * t + x * P * t) + s * (x * P + c)) * Y)
  r7 : c * ((1 - σ) * (1 - σ)) * (t * w) ≤ R * (κ - n + t * (u * w))

section reduce
variable {x y s u p g e J c z Y : ℝ} (h : Gap x y s u p g e J c z Y)
include h

theorem gap_J0 : 0 < J := by have := h.hJ; have := h.y0; have := h.xy; linarith
theorem gap_σ1 : s * (1 + u) < 1 ∧ 0 < c := by
  have h1 := h.rm; have := h.z0; have := h.hc; have := h.xy; have := h.x0
  have c0 : 0 < c := by linarith
  have := mul_pos c0 h.g0
  refine ⟨?_, c0⟩
  have h2 : c * (s * (1 + u)) < c * 1 := by linarith
  exact lt_of_mul_lt_mul_left h2 c0.le
theorem gap_s1 : s < 1 := by
  have := (gap_σ1 h).1; have := mul_pos h.s0 h.u0; linarith
theorem gap_pc : p ≤ c * y := by
  have s1 := gap_s1 h
  have h1 := h.r4
  have := mul_pos h.p0 (mul_pos h.p0 h.s0)
  have h2 : p * (1 - s) ≤ c * y * (1 - s) := by linarith
  exact le_of_mul_le_mul_right h2 (by linarith)
theorem gap_cs1 : c * s < 1 := by
  have := gap_s1 h; have := h.hc; have := mul_pos h.y0 h.s0; rw [h.hc]; linarith
theorem gap_xcs : y * (1 - c * s) < x - c * s := by
  have h1 := h.z0
  rw [h.hz] at h1
  have := mul_le_mul_of_nonneg_right (gap_pc h) h.s0.le
  linarith
theorem gap_cx : c * s < x := by
  have := gap_xcs h
  have := mul_pos h.y0 (sub_pos.2 (gap_cs1 h)); linarith
theorem gap_yx : y < x := by
  have h1 := gap_xcs h
  have h2 := mul_pos (gap_σ1 h).2 h.s0
  have h3 : y * (c * s) ≤ 1 * (c * s) := mul_le_mul_of_nonneg_right (by have := h.xy; have := h.x0; linarith) h2.le
  linarith
theorem gap_r1' : y * (1 - c * s) ≤ u * (J + c * s) := by
  have := gap_xcs h; have := h.r1; have := h.hJ; linarith
theorem gap_D : 0 < J ^ 2 - x * c * s := by
  have h1 := h.r2
  have c0 := (gap_σ1 h).2
  have := mul_pos (mul_pos h.x0 c0) (mul_pos h.u0 (add_pos (gap_J0 h) (mul_pos c0 h.s0)))
  have h2 : 0 < p * (J ^ 2 - x * c * s) := by linarith
  exact pos_of_mul_pos_right h2 h.p0.le
theorem gap_gJ : c * g ≤ J := by
  have h1 := h.rm
  rw [h.hz] at h1
  have := h.hc; have := h.hJ
  have := mul_pos h.p0 h.s0
  have := mul_pos (gap_σ1 h).2 (mul_pos h.s0 h.u0)
  linarith
theorem gap_N : 0 < J + c * e - c * g - p * s := by
  have h1 := h.rm
  rw [h.hz] at h1
  have := h.hc; have := h.hJ
  have c0 := (gap_σ1 h).2
  have := mul_pos c0 (mul_pos h.s0 h.u0)
  have := mul_pos c0 h.s0
  have := mul_lt_mul_of_pos_left h.se c0
  linarith
theorem gap_E : 0 < c ^ 2 * g + s * (p * (c - J) - c * J * u) := by
  have h1 := h.r5
  have s1 := gap_s1 h
  have h2 : 0 < c ^ 2 * s * p * (1 - s + p * s) := by
    have := (gap_σ1 h).2; have := h.s0; have := h.p0
    have : 0 < 1 - s + p * s := by have := mul_pos h.p0 h.s0; linarith
    positivity
  exact pos_of_mul_pos_right (h2.trans_le h1) (mul_pos h.y0 (gap_N h)).le
theorem gap_r5 : c ^ 2 * s * p * (1 - s) ≤ y * (J + c * (e - g)) * (c ^ 2 * g + s * (p * (c - J) - c * J * u)) := by
  have h1 := h.r5
  have c0 := (gap_σ1 h).2
  have ps := mul_pos h.p0 h.s0
  have a : 0 ≤ c ^ 2 * s * p * (p * s) := by have := h.s0; have := h.p0; positivity
  have b := mul_nonneg (mul_nonneg h.y0.le ps.le) (gap_E h).le
  linarith
end reduce

theorem r5_div {x n u P c J g N s y p : ℝ} (x0 : 0 < x) (n0 : 0 < n) (s0 : 0 < s) (u0 : 0 < u) (c0 : 0 < c) (N0 : 0 < N)
    (hy : y = x * n) (hp : p = u * (x * P)) (hcJ : c - J = x * (1 - n))
    (h : c ^ 2 * s * p * (1 - s) ≤ y * N * (c ^ 2 * g + s * (p * (c - J) - c * J * u))) :
    P * (c * (1 - s) / (n * N) - x * x * ((1 - n) / c)) + J ≤ c * g / (s * u) := by
  have k : 0 < y * N * (c * s * u) := by rw [hy]; positivity
  have e : c * g / (s * u) - (P * (c * (1 - s) / (n * N) - x * x * ((1 - n) / c)) + J)
      = (y * N * (c ^ 2 * g + s * (p * (c - J) - c * J * u)) - c ^ 2 * s * p * (1 - s)) / (y * N * (c * s * u)) := by
    rw [hcJ, hp, hy]; field_simp; ring
  have := div_nonneg (sub_nonneg.2 h) k.le
  rw [← e] at this
  linarith

theorem r7_div {x n t u P c J g s p z κ w σ Y : ℝ} (x0 : 0 < x) (u0 : 0 < u) (s0 : 0 < s) (c0 : 0 < c) (cg0 : 0 < g)
    (hs : s = x * t) (hp : p = u * (x * P)) (hz : z = x * (κ - n)) (hg : c * g = s * (u * w)) (F0 : 0 ≤ 1 - σ + Y)
    (h : c ^ 2 * g * (1 - σ) ^ 2 * x ≤ (u * (x + p * s) * J * (z + c * g) + s * u * c * z * x) * (1 - σ + Y) +
      (z + c * g) * (J * ((x + p * s) * (1 + u) - x) + x * s * (p + c * u)) * Y) :
    c * ((1 - σ) * (1 - σ)) * (t * w) ≤ ((J * (1 + p * t) + s * c) * (1 - σ + Y)
      + (J * (1 + p * t + x * P * t) + s * (x * P + c)) * Y) * (κ - n + t * (u * w)) := by
  have a : 0 ≤ s * u * c * (c * g) * x * (1 - σ + Y) := by positivity
  have k : 0 < x * x * u := by positivity
  refine le_of_mul_le_mul_left (a := x * x * u) ?_ k
  have h1 : c * (c * g) * (1 - σ) ^ 2 * x ≤ (u * (x + p * s) * J * (z + c * g) + s * u * c * (z + c * g) * x) * (1 - σ + Y) +
      (z + c * g) * (J * ((x + p * s) * (1 + u) - x) + x * s * (p + c * u)) * Y := by linarith
  rw [hg, hz] at h1
  have e : x * (κ - n) + s * (u * w) = x * (κ - n + t * (u * w)) := by rw [hs]; ring
  rw [e] at h1
  generalize κ - n + t * (u * w) = D at *
  rw [hp] at h1 ⊢
  rw [hs] at h1 ⊢
  linarith

theorem pt_of_gap {x y s u p g e J c z Y : ℝ} (h : Gap x y s u p g e J c z Y) :
    ∃ P κ w V R, Pt x y s u p g e J c (y / x) (s / x) P κ w (s * (1 + u)) Y V R ∧ z = x * (κ - y / x) := by
  have x0 := h.x0
  have y0 := h.y0
  have s0 := h.s0
  have u0 := h.u0
  have p0 := h.p0
  have g0 := h.g0
  have J0 := gap_J0 h
  obtain ⟨σ1, c0⟩ := gap_σ1 h
  have hy : y = x * (y / x) := by field_simp
  have hs : s = x * (s / x) := by field_simp
  have hp : p = u * (x * (p / (x * u))) := by field_simp
  have hz : z = x * (1 - (c - p) * (s / x) - y / x) := by rw [h.hz]; field_simp; ring
  have hcJ : c - J = x * (1 - y / x) := by rw [h.hc, h.hJ]; field_simp; ring
  have hcJ0 : 0 < c - J := by have := gap_yx h; have := h.hc; have := h.hJ; linarith
  have hg : c * g = s * (u * (c * g / (s * u))) := by field_simp
  have hN : 0 < J + c * (e - g) := by have := gap_N h; have := mul_pos p0 s0; linarith
  have hY : Y = e + g + s * (x * (1 - y / x)) * (p + c * u) / c / c := by
    rw [← hcJ]
    have := h.hY
    field_simp
    linarith
  have Y0 : 0 ≤ Y := by
    have e0 := s0.trans h.se
    rw [hY, ← hcJ]; positivity
  have κn : 0 < 1 - (c - p) * (s / x) - y / x := by
    have := h.z0; rw [hz] at this; exact pos_of_mul_pos_right this x0.le
  have six := h.r6
  have B : J * (c - p) + (1 + u) * (J * (z + y) + (c + z + y) * z) - x * (p + c * u)
      = c * (1 - (x + y)) + x * (1 - (c - p) * (s / x)) * (2 - (x + (y + y)) + x * (1 - (c - p) * (s / x)))
        + u * (x * (1 - (c - p) * (s / x)) * (2 - (x + (y + y)) + x * (1 - (c - p) * (s / x))) - c * (x + y)) - p := by
    have : x * (1 - (c - p) * (s / x)) = z + y := by rw [h.hz]; field_simp; ring
    rw [this, h.hJ, h.hc]; ring
  rw [B] at six
  have V0 := six
  generalize hV : c * (1 - (x + y)) + x * (1 - (c - p) * (s / x)) * (2 - (x + (y + y)) + x * (1 - (c - p) * (s / x)))
        + u * (x * (1 - (c - p) * (s / x)) * (2 - (x + (y + y)) + x * (1 - (c - p) * (s / x))) - c * (x + y)) - p = V at *
  have D1 : 0 < z + c * g := add_pos h.z0 (mul_pos c0 g0)
  have V1 : 0 < V := by
    have a : 0 < c ^ 2 * g * (1 - s * (1 + u)) * x := by have := sub_pos.2 σ1; positivity
    exact pos_of_mul_pos_right (a.trans_le V0) (mul_pos s0 D1).le
  refine ⟨p / (x * u), 1 - (c - p) * (s / x), c * g / (s * u), V, _, 
    { hJ := h.hJ, hc := h.hc, hy := hy, hs := hs, hp := hp, hσ := rfl, x0 := x0, n0 := by positivity, t0 := by positivity
      u0 := u0, P0 := by positivity, g0 := g0, e0 := s0.trans h.se, J0 := J0, c0 := c0, w0 := by positivity, Y0 := Y0
      n1 := (div_le_one x0).2 (gap_yx h).le, s1 := gap_s1 h, σ1 := σ1, xy := h.xy, pc := gap_pc h, cs := gap_cs1 h
      ct := ?_, r1 := ?_, r1' := gap_r1' h, D0 := gap_D h, r2 := ?_, re := h.re.le, N0 := hN
      r5 := r5_div x0 (by positivity) s0 u0 c0 hN hy hp hcJ (gap_r5 h), hκ := rfl, κn := κn, hV := hV.symm, V0 := V1
      r6 := ?_, hg := hg, gJ := gap_gJ h, hY := hY, hR := rfl
      r7 := r7_div x0 u0 s0 c0 g0 hs hp hz hg (by linarith) h.r7 }, hz⟩
  · rw [← mul_div_assoc, div_lt_one x0]; exact gap_cx h
  · have e : x * (1 - c * (s / x)) = x - c * s := by field_simp
    have := h.r1; have := h.hJ
    rw [e]; linarith
  · have e : p / (x * u) * (J ^ 2 - x * c * s) = p * (J ^ 2 - x * c * s) / (x * u) := by ring
    rw [e, le_div_iff₀ (by positivity)]
    have := h.r2; linarith
  · have k : 0 < x * s := by positivity
    refine le_of_mul_le_mul_left (a := x * s) ?_ k
    generalize c * g / (s * u) = w at *
    have a1 : c ^ 2 * g * (1 - s * (1 + u)) * x = c * (s * (u * w)) * (1 - s * (1 + u)) * x := by rw [← hg]; ring
    rw [a1, hg, hz] at six
    have a2 : x * s * (u * w * (c * (1 - s * (1 + u)) - s / x * V))
      = c * (s * (u * w)) * (1 - s * (1 + u)) * x - s * (s * (u * w)) * V := by field_simp
    rw [a2]; linarith

/-- The point `(x, n, t, u)` lies in the box `X`. -/
structure In (X : Box) (x n t u : ℝ) : Prop where
  x0 : L X.x0 x
  x1 : U X.x1 x
  n0 : L X.n0 n
  n1 : U X.n1 n
  t0 : L X.t0 t
  t1 : U X.t1 t
  u0 : L X.u0 u
  u1 : U X.u1 u

/-- The ends `T` are right. -/
structure Ok (T : St) (u p g : ℝ) : Prop where
  u : U T.u u
  p : U T.p p
  g : L T.g g

/-- The lower end of `p / (x u)` increases in `x`, `c` and `s`. -/
theorem pl_mono {x c s X C S : ℝ} (X0 : 0 ≤ X) (Xx : X ≤ x) (x1 : x ≤ 1) (C0 : 0 ≤ C) (Cc : C ≤ c) (S0 : 0 ≤ S) (Ss : S ≤ s)
    (D : 0 < (1 - x) ^ 2 - x * c * s) :
    0 < (1 - X) * (1 - X) - X * C * S ∧
      C * ((1 - X) + C * S) / ((1 - X) * (1 - X) - X * C * S) ≤ c * ((1 - x) + c * s) / ((1 - x) ^ 2 - x * c * s) := by
  have c0 := C0.trans Cc
  have s0 := S0.trans Ss
  have q : C * S ≤ c * s := mul_le_mul Cc Ss S0 c0
  have q0 : 0 ≤ C * S := mul_nonneg C0 S0
  have d1 : X * (C * S) ≤ x * (c * s) := mul_le_mul Xx q q0 (X0.trans Xx)
  have d2 : (1 - x) * (1 - x) ≤ (1 - X) * (1 - X) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have D1 : 0 < (1 - X) * (1 - X) - X * C * S := by linarith
  refine ⟨D1, ?_⟩
  have x2 : 0 < 1 - x := by
    rcases (sub_nonneg.2 x1).eq_or_lt with e | e
    · rw [← e] at D
      have := mul_nonneg (mul_nonneg (X0.trans Xx) c0) s0
      linarith
    · exact e
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_le_mul Cc ?_ (div_nonneg (by linarith) D1.le) c0
  -- first `x` goes from `X` to `x` at `C S`, then `C S` grows
  have D2 : 0 < (1 - x) * (1 - x) - x * (C * S) := by
    have := mul_le_mul_of_nonneg_left q (X0.trans Xx); linarith
  refine le_trans (b := ((1 - x) + C * S) / ((1 - x) * (1 - x) - x * (C * S))) ?_ ?_
  · rw [div_le_div_iff₀ D1 D2, mul_assoc X C S]
    generalize C * S = m at *
    have a := mul_nonneg (sub_nonneg.2 Xx) (show 0 ≤ (1 - x) * (1 - X) + m * (1 - x) + m * (1 - X) + m + m * m by
      have := mul_nonneg x2.le (show 0 ≤ 1 - X by linarith)
      have := mul_nonneg q0 x2.le
      have := mul_nonneg q0 (show 0 ≤ 1 - X by linarith)
      have := mul_nonneg q0 q0
      linarith)
    linarith
  · rw [div_le_div_iff₀ D2 D]
    have a := mul_nonneg (sub_nonneg.2 q) (show 0 ≤ (1 - x) * (1 - x) + x * (1 - x) by
      have := mul_nonneg x2.le x2.le; have := mul_nonneg (X0.trans Xx) x2.le; linarith)
    linarith

/-- `A m ≤ R (k + u m)` holds for smaller `m`, too. -/
theorem less_ok {A R k u m M : ℝ} (R0 : 0 ≤ R) (k0 : 0 ≤ k) (m0 : 0 ≤ m) (mM : m ≤ M) (h : A * M ≤ R * (k + u * M)) :
    A * m ≤ R * (k + u * m) := by
  rcases le_total (A - R * u) 0 with e | e
  · have := mul_nonneg (neg_nonneg.2 e) m0
    have := mul_nonneg R0 k0
    linarith
  · have := mul_le_mul_of_nonneg_left mM e
    linarith

/-! ## The bounds on a box -/

section bounds
variable {X : Box} {x y s u p g e J c n t P κ w σ Y V R : ℝ} (q : Pt x y s u p g e J c n t P κ w σ Y V R) (b : In X x n t u)

/-- An end as a number. -/
theorem v_nn (a : ℕ) : (0:ℝ) ≤ (a : ℝ) / 16777216 := by positivity

include q b

theorem y0_ok : L (y0 X) y := by rw [q.hy]; exact L_mL b.x0 b.n0
theorem y1_ok : U (y1 X) y := by rw [q.hy]; exact U_mU b.x1 b.n1
theorem c0_ok : L (c0 X) c := by
  rw [q.hc]; exact L_sub L_one (y1_ok q b) (by rw [← q.hc]; exact q.c0.le)
theorem c1_ok : U (c1 X) c := by
  rw [q.hc]; exact U_sub U_one (y0_ok q b) (by rw [← q.hc]; exact q.c0.le)
theorem s0_ok : L (s0 X) s := by rw [q.hs]; exact L_mL b.x0 b.t0
theorem s1_ok : U (s1 X) s := by rw [q.hs]; exact U_mU b.x1 b.t1
theorem J0_ok : L (J0 X) J := by
  rw [q.hJ]; exact L_sub L_one b.x1 (by rw [← q.hJ]; exact q.J0.le)
theorem J1_ok : U (J1 X) J := by
  rw [q.hJ]; exact U_sub U_one b.x0 (by rw [← q.hJ]; exact q.J0.le)
theorem q0_ok : L (q0 X) (1 - c * s) := L_sub L_one (U_mU (c1_ok q b) (s1_ok q b)) (by have := q.cs; linarith)
theorem A1_ok : U (A1 X) (J + c * s) := U_add (J1_ok q b) (U_mU (c1_ok q b) (s1_ok q b))
theorem v0_ok : L (v0 X) (x * (1 - c * t)) := L_mL b.x0 (L_sub L_one (U_mU (c1_ok q b) b.t1) (by have := q.ct; linarith))

omit b in
theorem s_pos : 0 < s := by rw [q.hs]; exact mul_pos q.x0 q.t0
omit b in
theorem y_pos : 0 < y := by rw [q.hy]; exact mul_pos q.x0 q.n0
omit b in
theorem p_pos : 0 < p := by rw [q.hp]; exact mul_pos q.u0 (mul_pos q.x0 q.P0)
omit b in
theorem A_pos : 0 < J + c * s := add_pos q.J0 (mul_pos q.c0 (s_pos q))

theorem ul_ok : L (ul X) u := by
  have A0 := A_pos q
  refine L_mx b.u0 (L_mx ?_ ?_)
  · have e : 1 - x * (1 - c * t) = J + c * s := by rw [q.hJ, q.hs]; ring
    refine (L_dL (v0_ok q b) (U_sub U_one (v0_ok q b) (by rw [e]; exact A0.le)) (by rw [e]; exact A0)).mono ?_
    rw [e, div_le_iff₀ A0]; exact q.r1
  · refine (L_dL (L_mL (y0_ok q b) (q0_ok q b)) (A1_ok q b) A0).mono ?_
    rw [div_le_iff₀ A0]; exact q.r1'

theorem pl_aux : 0 < (1 - (X.x0 : ℝ) / 16777216) * (1 - (X.x0 : ℝ) / 16777216)
      - (X.x0 : ℝ) / 16777216 * ((c0 X : ℝ) / 16777216) * ((s0 X : ℝ) / 16777216) ∧
    (c0 X : ℝ) / 16777216 * ((1 - (X.x0 : ℝ) / 16777216) + (c0 X : ℝ) / 16777216 * ((s0 X : ℝ) / 16777216)) /
      ((1 - (X.x0 : ℝ) / 16777216) * (1 - (X.x0 : ℝ) / 16777216)
        - (X.x0 : ℝ) / 16777216 * ((c0 X : ℝ) / 16777216) * ((s0 X : ℝ) / 16777216)) ≤ P := by
  have D := q.D0
  have r2 := q.r2
  have J0 := q.J0
  rw [q.hJ] at D r2 J0
  obtain ⟨h1, h2⟩ := pl_mono (v_nn _) b.x0.le (by linarith) (v_nn _) (c0_ok q b).le (v_nn _) (s0_ok q b).le D
  exact ⟨h1, h2.trans ((div_le_iff₀ D).2 r2)⟩

theorem Dn_ok : U (Dn X) ((1 - (X.x0 : ℝ) / 16777216) * (1 - (X.x0 : ℝ) / 16777216)
      - (X.x0 : ℝ) / 16777216 * ((c0 X : ℝ) / 16777216) * ((s0 X : ℝ) / 16777216)) := by
  have x1 := b.x0.le
  have J0 := q.J0
  rw [q.hJ] at J0
  have h := U_sub U_one (L_self X.x0) (by linarith)
  exact U_sub (U_mU h h) (L_mL (L_mL (L_self _) (L_self _)) (L_self _)) (pl_aux q b).1.le

theorem pl_ok : L (pl X) P := by
  have x1 := b.x0.le
  have J0 := q.J0
  rw [q.hJ] at J0
  have h : L (J1 X) (1 - (X.x0 : ℝ) / 16777216) := L_sub L_one (U_self X.x0) (by linarith)
  exact (L_dL (L_mL (L_self _) (L_add h (L_mL (L_self _) (L_self _)))) (Dn_ok q b) (pl_aux q b).1).mono (pl_aux q b).2

omit b in
theorem uP : u * P ≤ c * n := by
  have h := q.pc
  rw [q.hp, q.hy] at h
  refine le_of_mul_le_mul_left ?_ q.x0
  linarith

theorem uh_ok : U (uh X) u := by
  refine cond_cases (P := fun c => U c u) _ (fun _ => b.u1) (fun e => U_mn b.u1 ?_)
  refine (U_dU (U_mU (c1_ok q b) b.n1) (pl_ok q b) (pos_of_ble_false e)).mono q.u0.le ?_
  rw [le_div_iff₀ q.P0]; exact uP q

theorem p0_ok : L (p0 X) p := by rw [q.hp]; exact L_mL (ul_ok q b) (L_mL b.x0 (pl_ok q b))

theorem st_ok : Ok (st X) u p g :=
  ⟨uh_ok q b, (U_mU (c1_ok q b) (y1_ok q b)).mono (p_pos q).le q.pc, L_zero q.g0.le⟩

theorem test1_ok (h : test1 X = true) : False := by
  revert h
  unfold test1
  refine cond_cases (P := fun c => c = true → False) _ (fun e _ => ?_) (fun _ h => ?_)
  · have := U_zero_le (Dn_ok q b) e
    have := (pl_aux q b).1
    linarith
  · have := lt_of_blt h (uh_ok q b) (ul_ok q b)
    linarith

/-! ## The bounds that use the ends `T` -/

variable {T : St} (o : Ok T u p g)
include o

theorem sm_ok : U (sm X T) σ := by rw [q.hσ]; exact U_mU (s1_ok q b) (U_add U_one o.u)
omit b o in
theorem de_pos : 0 < 1 - c * σ := by
  have := mul_lt_mul_of_pos_left q.σ1 q.c0
  have := q.hc; have := y_pos q
  linarith
theorem de_ok : L (de X T) (1 - c * σ) := L_sub L_one (U_mU (c1_ok q b) (sm_ok q b o)) (de_pos q).le

theorem e1_ok (d : 0 < de X T) : U (e1 X T) e := by
  refine (U_dU (U_mU (J1_ok q b) (sm_ok q b o)) (de_ok q b o) d).mono q.e0.le ?_
  rw [le_div_iff₀ (de_pos q)]; exact q.re

theorem nN_ok (d : 0 < de X T) : U (nN X T) (n * (J + c * max 0 (e - g))) :=
  U_mU b.n1 (U_add (J1_ok q b) (U_mU (c1_ok q b) (U_subMax (e1_ok q b o d) o.g)))

/-- The numbers of a box can be used. -/
structure Good (X : Box) (T : St) : Prop where
  d : 0 < de X T
  c : 0 < c0 X
  w : 0 < cS X T
  a : 0 < al X T

omit q b o in
theorem good_ok (h : good X T = true) : Good X T := by
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨h2, h⟩ := both_true h
  obtain ⟨h3, h4⟩ := both_true h
  exact ⟨pos_of_blt h1, pos_of_blt h2, pos_of_blt h3, pos_of_blt h4⟩

variable (G : Good X T)
include G

/-- The coefficient of `P` in the lower end of `w`. -/
theorem al_ok : L (al X T) (c * (1 - s) / (n * (J + c * max 0 (e - g))) - x * x * ((1 - n) / c)) := by
  have m := le_max_left 0 (e - g)
  have N0 : 0 < n * (J + c * max 0 (e - g)) := mul_pos q.n0 (by have := mul_nonneg q.c0.le m; have := q.J0; linarith)
  refine L_of_max (L_subMax (L_dL (L_mL (c0_ok q b) (L_sub L_one (s1_ok q b) (by have := q.s1; linarith))) (nN_ok q b o G.d) N0) ?_) G.a
  rw [← mul_div_assoc]
  exact U_dU (U_mU (U_mU b.x1 b.x1) (U_sub U_one b.n0 (by have := q.n1; linarith))) (c0_ok q b) G.c

omit b o G in
theorem al_le : P * (c * (1 - s) / (n * (J + c * max 0 (e - g))) - x * x * ((1 - n) / c)) + J ≤ w := by
  refine le_trans ?_ q.r5
  have := q.P0
  have N1 := mul_pos q.n0 q.N0
  have m : c * (e - g) ≤ c * max 0 (e - g) := mul_le_mul_of_nonneg_left (le_max_right _ _) q.c0.le
  have h : c * (1 - s) / (n * (J + c * max 0 (e - g))) ≤ c * (1 - s) / (n * (J + c * (e - g))) :=
    div_le_div_of_nonneg_left (mul_nonneg q.c0.le (by have := q.s1; linarith)) N1 (mul_le_mul_of_nonneg_left (by linarith) q.n0.le)
  have := mul_le_mul_of_nonneg_left h q.P0.le
  linarith

theorem cS_ok : L (cS X T) w := (L_add (L_mL (pl_ok q b) (al_ok q b o G)) (J0_ok q b)).mono (al_le q)

omit G b o in
theorem cp : 0 ≤ c - p := by
  have h := q.pc
  have := mul_nonneg q.c0.le (show 0 ≤ 1 - y by have := q.hc; have := q.c0; linarith)
  linarith
omit o G b in
theorem κ1 : κ ≤ 1 := by
  have h := q.pc
  have := mul_nonneg q.c0.le (show 0 ≤ 1 - y by have := q.hc; have := q.c0; linarith)
  have := mul_nonneg (show 0 ≤ c - p by linarith) q.t0.le
  rw [q.hκ]; linarith
omit o G b in
theorem κ0 : 0 < κ := by have := q.κn; have := q.n0; linarith

omit G in
theorem ka1_ok : U (ka1 X T) κ := by
  have k0 := κ0 q
  refine U_mn (U_one.mono k0.le (κ1 q)) ?_
  rw [q.hκ] at k0 ⊢
  exact U_sub U_one (L_mL (L_sub (c0_ok q b) o.p (cp q)) b.t0) k0.le

omit G in
theorem ka_ok : U (ka X T) κ := by
  refine cond_cases (P := fun c => U c κ) _ (fun _ => ka1_ok q b o) (fun e => U_mn (ka1_ok q b o) ?_)
  refine (U_add (U_dU (U_mU o.u (A1_ok q b)) b.x0 (pos_of_ble_false e)) (U_mU o.p b.t1)).mono (κ0 q).le ?_
  have h : 1 - c * t ≤ u * (J + c * s) / x := by
    rw [le_div_iff₀ q.x0]; have := q.r1; linarith
  rw [q.hκ]; linarith

omit G in
theorem kn_ok : U (kn X T) (κ - n) := U_sub (ka_ok q b o) b.n0 q.κn.le
omit G in
theorem kh_ok : U (kh X T) (x * κ) := U_mU b.x1 (ka_ok q b o)
omit G in
theorem Ah_ok : U (Ah X T) (x * κ * (2 - (x + (y + y)) + x * κ)) := by
  have two : U 33554432 2 := ⟨by norm_num, by norm_num⟩
  have h : y ≤ x := by rw [q.hy]; have := mul_le_mul_of_nonneg_left q.n1 q.x0.le; linarith
  exact U_mU (kh_ok q b o) (U_add (U_sub two (L_add b.x0 (L_add (y0_ok q b) (y0_ok q b))) (by have := q.xy; linarith)) (kh_ok q b o))
omit o G in
theorem Bl_ok : L (Bl X) (c * (x + y)) := L_mL (c0_ok q b) (L_add b.x0 (y0_ok q b))

omit G in
theorem V_ok : U (Vh X T) V := by
  have h := U_subMax (U_add (U_add (U_mU (c1_ok q b) (U_sub U_one (L_add b.x0 (y0_ok q b)) (by have := q.xy; linarith))) (Ah_ok q b o))
    (U_mU o.u (U_subMax (Ah_ok q b o) (Bl_ok q b)))) (L_add (p0_ok q b) (L_mL (ul_ok q b) (L_subMax (Bl_ok q b) (Ah_ok q b o))))
  refine h.mono q.V0.le ?_
  refine le_trans (le_of_eq ?_) (le_max_right _ _)
  rw [q.hV]
  generalize x * κ * (2 - (x + (y + y)) + x * κ) = A
  generalize c * (x + y) = B
  rcases le_total A B with k | k
  · rw [max_eq_left (by linarith : A - B ≤ 0), max_eq_right (by linarith : 0 ≤ B - A)]; ring
  · rw [max_eq_right (by linarith : 0 ≤ A - B), max_eq_left (by linarith : B - A ≤ 0)]; ring

omit G in
theorem Ld_max : L (Ld X T) (max 0 (c * (1 - σ) - t * V)) :=
  L_subMax (L_mL (c0_ok q b) (L_sub L_one (sm_ok q b o) (by have := q.σ1; linarith))) (U_mU b.t1 (V_ok q b o))

omit b o G in
theorem r6_max {m : ℝ} (h : m ≤ u * w) : m * max 0 (c * (1 - σ) - t * V) ≤ (κ - n) * V := by
  have k0 := mul_pos q.κn q.V0
  rcases max_cases 0 (c * (1 - σ) - t * V) with ⟨e, _⟩ | ⟨e, k⟩ <;> rw [e]
  · linarith
  · exact (mul_le_mul_of_nonneg_right h k.le).trans q.r6

theorem test6_ok (h : test6 X T = true) : False := by
  revert h
  unfold test6
  refine cond_cases (P := fun c => c = true → False) _ (fun e _ => ?_) (fun _ h => ?_)
  · have := U_zero_le (kn_ok q b o) e; have := q.κn; linarith
  · have := lt_of_blt h (U_mU (kn_ok q b o) (V_ok q b o)) (L_mL (L_mL (ul_ok q b) (cS_ok q b o G)) (Ld_max q b o))
    have := r6_max q le_rfl
    linarith

omit G in
theorem Cg_ok (l : 0 < Ld X T) : U (Cg X T) (u * w) := by
  have h := L_of_max (Ld_max q b o) l
  refine (U_dU (U_mU (kn_ok q b o) (V_ok q b o)) h l).mono (mul_pos q.u0 q.w0).le ?_
  rw [le_div_iff₀ (L_max_pos h l)]; exact q.r6

theorem next_g : L (dL (mL (s0 X) (mL (ul X) (cS X T))) (c1 X)) g := by
  refine (L_dL (L_mL (s0_ok q b) (L_mL (ul_ok q b) (cS_ok q b o G))) (c1_ok q b) q.c0).mono ?_
  rw [← q.hg, mul_div_cancel_left₀ _ q.c0.ne']

theorem next_u (l : 0 < Ld X T) : U (mn T.u (dU (Cg X T) (cS X T))) u := by
  refine U_mn o.u ((U_dU (Cg_ok q b o l) (cS_ok q b o G) G.w).mono q.u0.le ?_)
  rw [mul_div_cancel_right₀ _ q.w0.ne']

theorem next_p (l : 0 < Ld X T) (v : 0 < ul X) :
    U (mU (mn T.u (dU (Cg X T) (cS X T))) (mU X.x1 (dU (Nat.sub (dU (Cg X T) (ul X)) (J0 X)) (al X T)))) p := by
  have a := al_ok q b o G
  have a0 := L_max_pos a G.a
  have k := al_le q
  have hw : U (dU (Cg X T) (ul X)) w := by
    refine (U_dU (Cg_ok q b o l) (ul_ok q b) v).mono q.w0.le ?_
    rw [mul_div_cancel_left₀ _ q.u0.ne']
  have k1 := mul_pos q.P0 a0
  rw [q.hp]
  refine U_mU (next_u q b o G l) (U_mU b.x1 ((U_dU (U_sub hw (J0_ok q b) (by linarith)) a G.a).mono q.P0.le ?_))
  rw [le_div_iff₀ a0]; linarith

theorem next_ok : Ok (next X T) u p g := by
  refine cond_cases (P := fun c => Ok c u p g) _ (fun _ => ⟨o.u, o.p, next_g q b o G⟩) (fun e => ?_)
  have l := pos_of_ble_false e
  refine ⟨next_u q b o G l, ?_, next_g q b o G⟩
  exact cond_cases (P := fun c => U c p) _ (fun _ => o.p) (fun e => U_mn o.p (next_p q b o G l (pos_of_ble_false e)))

theorem gh_ok : U (gh X T) g := by
  have h : U (dU (J1 X) (c0 X)) g := by
    refine (U_dU (J1_ok q b) (c0_ok q b) G.c).mono q.g0.le ?_
    rw [le_div_iff₀ q.c0]; have := q.gJ; linarith
  refine cond_cases (P := fun c => U c g) _ (fun _ => h) (fun e => U_mn h ?_)
  refine (U_dU (U_mU (s1_ok q b) (Cg_ok q b o (pos_of_ble_false e))) (c0_ok q b) G.c).mono q.g0.le ?_
  rw [← q.hg, mul_div_cancel_left₀ _ q.c0.ne']

omit G in
theorem Ph_ok (d : 0 < q0 X) : U (Ph X T) (x * P) := by
  have k0 := mul_pos q.x0 q.P0
  have cs : 0 < 1 - c * s := by have := q.cs; linarith
  have h : U (dU (mU (c1 X) (A1 X)) (q0 X)) (x * P) := by
    refine (U_dU (U_mU (c1_ok q b) (A1_ok q b)) (q0_ok q b) d).mono k0.le ?_
    rw [le_div_iff₀ cs]
    have h1 := q.pc
    rw [q.hp] at h1
    have h2 := mul_le_mul_of_nonneg_left q.r1' q.c0.le
    have h3 := mul_le_mul_of_nonneg_right h1 cs.le
    refine le_of_mul_le_mul_left ?_ q.u0
    linarith
  refine cond_cases (P := fun c => U c (x * P)) _ (fun _ => h) (fun e => U_mn h ?_)
  refine (U_dU o.p (ul_ok q b) (pos_of_ble_false e)).mono k0.le ?_
  rw [q.hp, mul_div_cancel_left₀ _ q.u0.ne']

omit q G in
theorem Rh_ok : U (Rh X T) (1 + p * t) := U_add U_one (U_mU o.p b.t1)

theorem Yh_ok : U (Yh X T) Y := by
  rw [q.hY]
  refine U_add (U_add (e1_ok q b o G.d) (gh_ok q b o G)) (U_dU (U_dU (U_mU (U_mU (s1_ok q b)
    (U_mU b.x1 (U_sub U_one b.n0 (by have := q.n1; linarith)))) (U_add o.p (U_mU (c1_ok q b) o.u))) (c0_ok q b) G.c) (c0_ok q b) G.c)

theorem RH_ok (d : 0 < q0 X) : U (RH X T) R := by
  have hσ : L (mL (s0 X) (Nat.add 16777216 (ul X))) σ := by rw [q.hσ]; exact L_mL (s0_ok q b) (L_add L_one (ul_ok q b))
  have P1 := Ph_ok q b o d
  have R1 := Rh_ok b o
  have Y1 := Yh_ok q b o G
  have Jx := J1_ok q b
  rw [q.hR]
  exact U_add (U_mU (U_add (U_mU Jx R1) (U_mU (s1_ok q b) (c1_ok q b))) (U_add (U_sub U_one hσ (by have := q.σ1; linarith)) Y1))
    (U_mU (U_add (U_mU Jx (U_add R1 (U_mU P1 b.t1))) (U_mU (s1_ok q b) (U_add P1 (c1_ok q b)))) Y1)

omit G in
theorem LH_ok : L (LH X T) (c * ((1 - σ) * (1 - σ))) := by
  have h := L_sub L_one (sm_ok q b o) (by have := q.σ1; linarith)
  exact L_mL (c0_ok q b) (L_mL h h)

theorem test7_ok (h : test7 X T = true) : False := by
  obtain ⟨h1, h⟩ := both_true h
  have r := RH_ok q b o G (pos_of_blt h1)
  have w1 := cS_ok q b o G
  have k := lt_of_blt h (U_mU r (U_add (kn_ok q b o) (U_mU (U_self X.t0) (U_mU o.u (U_self (cS X T))))))
    (L_mL (LH_ok q b o) (L_mL (L_self X.t0) (L_self (cS X T))))
  have m : (X.t0 : ℝ) / 16777216 * ((cS X T : ℝ) / 16777216) ≤ t * w := mul_le_mul b.t0.le w1.le (v_nn _) q.t0.le
  have r7 := q.r7
  rw [show t * (u * w) = u * (t * w) by ring] at r7
  have := less_ok r.1 q.κn.le (mul_nonneg (v_nn _) (v_nn _)) m r7
  linarith

/-- The conclusions. -/
structure Res (x y s p g e c κ n t u w : ℝ) : Prop where
  hx : x ≤ 155 / 1000
  hy : y ≤ 81 / 1000
  hs : s ≤ 229 / 10000
  hr : s * (1 - p / c) ≤ 223 / 10000
  hk : x * κ ≤ 144 / 1000
  hg : g ≤ 154 / 10000
  he : e ≤ 229 / 10000
  hm : x * (κ - n) + s * (u * w) ≤ 105 / 1000 * c
  hgq : 4 * (t * (u * w)) ≤ κ - n
  hrm : c * t ≤ κ - n + t * (u * w)

omit q b o G in
theorem num_le {a N : ℕ} {z B : ℝ} (h : Nat.ble a N = true) (k : U a z) (hB : (N : ℝ) ≤ 16777216 * B) : z ≤ B := by
  have := of_ble h; have := k.2; linarith

omit G in
theorem gq1 (l : 0 < Ld X T) (h : Nat.ble (mU (Nat.mul 4 X.t1) (Vh X T)) (Ld X T) = true) : 4 * (t * (u * w)) ≤ κ - n := by
  have h4 : U (Nat.mul 4 X.t1) (4 * t) := by
    have := b.t1.2
    refine ⟨by have := q.t0; linarith, ?_⟩
    rw [Nat.mul_eq]; push_cast; linarith
  have h1 := le_of_ble h (U_mU h4 (V_ok q b o)) (L_of_max (Ld_max q b o) l)
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos q.u0 q.w0).le
  refine le_of_mul_le_mul_right ?_ q.V0
  have := q.r6
  linarith

theorem Gh_ok (d : 0 < q0 X) (l : 0 < LH X T) : ∃ H, U (Gh X T) H ∧ t * w ≤ H * (κ - n + t * (u * w)) := by
  have a := LH_ok q b o
  have a0 := L_max_pos a l
  refine ⟨_, U_dU (RH_ok q b o G d) a l, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ a0]
  have := q.r7
  linarith

theorem gq2 (d : 0 < q0 X) (l : 0 < LH X T) (h : Nat.ble (mU T.u (Gh X T)) 3355443 = true) : 4 * (t * (u * w)) ≤ κ - n := by
  obtain ⟨H, h1, h2⟩ := Gh_ok q b o G d l
  have h3 : u * H ≤ 1 / 5 := num_le h (U_mU o.u h1) (by norm_num)
  have D : 0 < κ - n + t * (u * w) := add_pos q.κn (mul_pos q.t0 (mul_pos q.u0 q.w0))
  have h4 := mul_le_mul_of_nonneg_left h2 q.u0.le
  have h5 := mul_le_mul_of_nonneg_right h3 D.le
  linarith

theorem rm_ok (d : 0 < q0 X) (l : 0 < LH X T) (h : Nat.ble (mU (c1 X) (Gh X T)) (cS X T) = true) :
    c * t ≤ κ - n + t * (u * w) := by
  obtain ⟨H, h1, h2⟩ := Gh_ok q b o G d l
  have h3 := le_of_ble h (U_mU (c1_ok q b) h1) (cS_ok q b o G)
  have D : 0 < κ - n + t * (u * w) := add_pos q.κn (mul_pos q.t0 (mul_pos q.u0 q.w0))
  have h4 := mul_le_mul_of_nonneg_left h2 q.c0.le
  have h5 := mul_le_mul_of_nonneg_right h3 D.le
  refine le_of_mul_le_mul_left ?_ q.w0
  linarith

theorem testC_ok (h : testC X T = true) : Res x y s p g e c κ n t u w := by
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨h2, h⟩ := both_true h
  obtain ⟨h3, h⟩ := both_true h
  obtain ⟨h4, h⟩ := both_true h
  obtain ⟨h6, h⟩ := both_true h
  obtain ⟨h7, h⟩ := both_true h
  obtain ⟨h8, h⟩ := both_true h
  obtain ⟨h9, h⟩ := both_true h
  obtain ⟨h10, h⟩ := both_true h
  obtain ⟨h11, h⟩ := both_true h
  obtain ⟨h12, h⟩ := both_true h
  obtain ⟨h13, h14⟩ := both_true h
  have d := pos_of_blt h1
  have l := pos_of_blt h2
  have l2 := pos_of_blt h3
  refine
    { hx := num_le h4 b.x1 (by norm_num), hy := num_le h6 (y1_ok q b) (by norm_num)
      hs := num_le h7 (s1_ok q b) (by norm_num), hr := num_le h8 ?_ (by norm_num), hk := num_le h9 (kh_ok q b o) (by norm_num)
      hg := num_le h10 (gh_ok q b o G) (by norm_num), he := num_le h11 (e1_ok q b o G.d) (by norm_num), hm := ?_, hgq := ?_
      hrm := rm_ok q b o G d l2 h14 }
  · have := cp q
    refine U_mU (s1_ok q b) (U_sub U_one (L_dL (p0_ok q b) (c1_ok q b) q.c0) ?_)
    rw [sub_nonneg, div_le_one q.c0]; linarith
  · have k := le_of_ble h12 (U_add (U_mU b.x1 (kn_ok q b o)) (U_mU (s1_ok q b) (Cg_ok q b o l)))
      (L_mL (x := 105 / 1000) (by unfold L; norm_num) (c0_ok q b))
    exact k
  · revert h13
    refine cond_cases (P := fun c => c = true → _) _ (fun e _ => gq1 q b o l e) (fun _ h => gq2 q b o G d l2 h)

theorem round_ok {k : ℕ} (h : round k X T = true) : Res x y s p g e c κ n t u w := by
  obtain ⟨_, h⟩ := both_true h
  revert h
  refine cond_cases (P := fun c => c = true → _) _ (fun _ h => (test6_ok q b o G h).elim) (fun _ => ?_)
  exact cond_cases (P := fun c => c = true → _) _ (fun _ h => (test7_ok q b o G h).elim) (fun _ h => testC_ok q b o G h)

end bounds

section leaves
variable {X : Box} {x y s u p g e J c n t P κ w σ Y V R : ℝ} (q : Pt x y s u p g e J c n t P κ w σ Y V R) {k : ℕ}
include q

theorem leaf_ok (h : leaf k X = true) (b : In X x n t u) : Res x y s p g e c κ n t u w := by
  revert h
  unfold leaf
  refine cond_cases (P := fun c => c = true → _) _ (fun _ h => (test1_ok q b h).elim) (fun _ => ?_)
  refine cond_cases (P := fun c => c = true → _) _ (fun _ h => ?_) (fun _ h => ?_)
  · exact round_ok q b (st_ok q b) (good_ok (both_true h).1) h
  · obtain ⟨h1, h⟩ := both_true h
    exact round_ok q b (next_ok q b (st_ok q b) (good_ok h1)) (good_ok (both_true h).1) h

end leaves

theorem cut_ok {X : Box} {x n t u : ℝ} (b : In X x n t u) (v f : ℕ) : In (low v f X) x n t u ∨ In (high v f X) x n t u := by
  have two : ∀ (m : ℕ) {s : ℝ}, 0 ≤ s → U m s ∨ L m s := fun m s s0 => by
    rcases le_total (16777216 * s) m with h | h
    · exact .inl ⟨s0, h⟩
    · exact .inr h
  unfold low high
  rcases Nat.beq v 1 with _ | _
  · rcases Nat.beq v 2 with _ | _
    · rcases Nat.beq v 3 with _ | _
      · exact (two (cut X.u0 X.u1 f) b.u0.pos).imp (fun h => { b with u1 := h }) (fun h => { b with u0 := h })
      · exact (two (cut X.t0 X.t1 f) b.t0.pos).imp (fun h => { b with t1 := h }) (fun h => { b with t0 := h })
    · exact (two (cut X.n0 X.n1 f) b.n0.pos).imp (fun h => { b with n1 := h }) (fun h => { b with n0 := h })
  · exact (two (cut X.x0 X.x1 f) b.x0.pos).imp (fun h => { b with x1 := h }) (fun h => { b with x0 := h })

/-- **Soundness**: a cover that passes gives the conclusions in each of its boxes. -/
theorem run_sound {x y s u p g e J c n t P κ w σ Y V R : ℝ} (q : Pt x y s u p g e J c n t P κ w σ Y V R) :
    ∀ (m d : ℕ) (l : List Box), run m d l = true → ∀ X ∈ l, In X x n t u → Res x y s p g e c κ n t u w := by
  intro m
  induction m with
  | zero =>
    intro d l e X hX
    have : l = [] := by simpa [run] using e
    rw [this] at hX
    cases hX
  | succ m ih =>
    intro d l e X hX b
    match l with
    | [] => cases hX
    | Z :: l =>
      unfold run at e
      dsimp only at e
      rcases e1 : Nat.blt (Nat.mod d 128) 16 with _ | _ <;> rw [e1] at e
      · rw [Bool.cond_false] at e
        have i := ih _ _ e
        rcases List.mem_cons.1 hX with rfl | hX
        · rcases cut_ok b (Nat.div (Nat.mod d 128) 16) (Nat.mod (Nat.mod d 128) 16) with k | k
          · exact i _ (by simp) k
          · exact i _ (by simp) k
        · exact i X (by simp [hX]) b
      · rw [Bool.cond_true] at e
        obtain ⟨e2, e⟩ := both_true e
        rcases List.mem_cons.1 hX with rfl | hX
        · exact leaf_ok q e2 b
        · exact ih _ _ e X hX b

/-- The row `r2` gives `c ≤ P J`, and `u P ≤ c n`. -/
theorem u_le_n {x y s u p g e J c n t P κ w σ Y V R : ℝ} (q : Pt x y s u p g e J c n t P κ w σ Y V R) : u ≤ n := by
  have h := uP q
  have r := q.r2
  have D := q.D0
  have a := mul_pos (mul_pos q.x0 q.c0) (s_pos q)
  have cs := mul_pos q.c0 (s_pos q)
  have J1 : J ≤ 1 := by have := q.hJ; have := q.x0; linarith
  -- `c ≤ P J`, so `c ≤ P`
  have h1 : c * J ≤ P * J * J := by
    have := mul_nonneg q.P0.le a.le
    have := mul_pos q.c0 cs
    linarith
  have h2 : c ≤ P * J := le_of_mul_le_mul_right h1 q.J0
  have h3 : P * J ≤ P * 1 := mul_le_mul_of_nonneg_left J1 q.P0.le
  have h4 : u * c ≤ u * P := mul_le_mul_of_nonneg_left (by linarith) q.u0.le
  exact le_of_mul_le_mul_left (by linarith) q.c0

end MinimalityExtra.PentagonalBipyramid.LowFGap.Cover

/-!
## The corner case: the bounds for the system

`MinimalityExtra.PentagonalBipyramid.LowFGap.gap_bounds`: every solution of `Gap` satisfies `Bounds`. They come from a cover by boxes.
-/

namespace MinimalityExtra.PentagonalBipyramid.LowFGap

namespace Cover

section
variable {x y s u p g e J c n t P κ w σ Y V R : ℝ} (q : Pt x y s u p g e J c n t P κ w σ Y V R)
include q

theorem t_le : t ≤ 2 := by
  have h : y ≤ x := by rw [q.hy]; have := mul_le_mul_of_nonneg_left q.n1 q.x0.le; linarith
  have c2 : 1 / 2 ≤ c := by have := q.hc; have := q.xy; linarith
  have := mul_le_mul_of_nonneg_right c2 q.t0.le
  have := q.ct
  linarith

/-- A box that contains the point, from bounds as fractions. -/
theorem in_box {X : Box} (h : (X.x0 : ℝ) ≤ 16777216 * x ∧ 16777216 * x ≤ X.x1 ∧ (X.n0 : ℝ) ≤ 16777216 * n ∧ 16777216 * n ≤ X.n1
    ∧ (X.t0 : ℝ) ≤ 16777216 * t ∧ 16777216 * t ≤ X.t1 ∧ (X.u0 : ℝ) ≤ 16777216 * u ∧ 16777216 * u ≤ X.u1) : In X x n t u :=
  ⟨h.1, ⟨q.x0.le, h.2.1⟩, h.2.2.1, ⟨q.n0.le, h.2.2.2.1⟩, h.2.2.2.2.1, ⟨q.t0.le, h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.1, ⟨q.u0.le, h.2.2.2.2.2.2.2⟩⟩

theorem res_of_pt : Res x y s p g e c κ n t u w := by
  have x0 := q.x0
  have n0 := q.n0
  have t0 := q.t0
  have u0 := q.u0
  have n1 := q.n1
  have u1 := u_le_n q
  have t2 := t_le q
  have x1 : x ≤ 1 := by have := q.xy; have := y_pos q; linarith
  rcases le_total x (144 / 1024) with h | h
  · refine run_sound q _ _ _ cover1 _ (List.mem_singleton_self _) (in_box q ?_)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
  rcases le_total x (160 / 1024) with h' | h'
  · refine run_sound q _ _ _ cover2 _ (List.mem_singleton_self _) (in_box q ?_)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
  · refine run_sound q _ _ _ cover3 _ (List.mem_singleton_self _) (in_box q ?_)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith

end

end Cover

open Cover in
/-- **The system has the bounds**. -/
theorem gap_bounds {x y s u p g e J c z Y : ℝ} (h : Gap x y s u p g e J c z Y) : Bounds x y s p g e J c z := by
  obtain ⟨P, κ, w, V, R, q, hz⟩ := pt_of_gap h
  have B := res_of_pt q
  have c0 := q.c0
  have s0 := q.x0
  have hκ : z + y = x * κ := by
    have := q.hy
    rw [hz]; linarith
  have hg := q.hg
  refine ⟨B.hx, B.hy, B.hs, ?_, by rw [hκ]; exact B.hk, B.hg, B.he, by rw [hz, hg]; exact B.hm, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right B.hr c0.le
    have e : s * (1 - p / c) * c = (c - p) * s := by field_simp
    rw [e] at h1; exact h1
  · have h1 := mul_le_mul_of_nonneg_left B.hgq q.x0.le
    have e : 4 * (s * (u * w)) = x * (4 * (s / x * (u * w))) := by have := q.x0.ne'; field_simp
    rw [hg, hz, e]; exact h1
  · have h1 := mul_le_mul_of_nonneg_left B.hrm q.x0.le
    have e : x * (c * (s / x)) = c * s := by have := q.x0.ne'; field_simp
    have e2 : x * (κ - y / x + s / x * (u * w)) = z + c * g := by rw [hz, hg]; have := q.x0.ne'; field_simp
    rw [e, e2] at h1
    have := mul_pos h.p0 h.s0
    linarith

end MinimalityExtra.PentagonalBipyramid.LowFGap
