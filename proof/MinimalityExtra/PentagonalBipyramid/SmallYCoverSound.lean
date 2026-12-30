module

public import MinimalityExtra.PentagonalBipyramid.SmallYEnds
public import MinimalityExtra.PentagonalBipyramid.SmallYCover

/-!
# The case `y ≤ 1`: soundness of the test of the cover
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.SmallY.Cover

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
theorem U_zero : U 0 0 := ⟨le_rfl, by simp⟩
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
theorem U_mx {z : ℝ} (h : U a x ∨ U b x) (e : z = x) : U (mx a b) z := by
  rw [e]
  refine cond_cases (P := fun c => U c x) _ (fun e => ?_) (fun e => ?_)
  · have e1 : (a : ℝ) ≤ b := by exact_mod_cast Nat.le_of_ble_eq_true e
    rcases h with h | h
    · exact ⟨h.1, h.2.trans e1⟩
    · exact h
  · have e1 : (b : ℝ) ≤ a := by
      have : ¬ a ≤ b := fun c => by rw [Nat.ble_eq_true_of_le c] at e; cases e
      exact_mod_cast (not_le.1 this).le
    rcases h with h | h
    · exact h
    · exact ⟨h.1, h.2.trans e1⟩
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
theorem of_ble_false (h : Nat.ble a b = false) : (b : ℝ) ≤ a := by
  have : ¬ a ≤ b := fun c => by rw [Nat.ble_eq_true_of_le c] at h; cases h
  exact_mod_cast (not_le.1 this).le
end arith

theorem both_true {u v : Bool} (h : cond u v false = true) : u = true ∧ v = true := by
  cases u
  · cases h
  · exact ⟨rfl, h⟩

/-! ## The facts used -/

/-- The facts about one solution of `Reduced` that the tests use, in the letters `x`, `a`, `J`, `t`, `r = y / L`, `XR = x a n / L`,
`w = x a / (1 + x)`, `q = n (1 - y) / L`. -/
structure Pt (n y D g B tau x a J t r XR w q : ℝ) : Prop where
  n0 : 0 < n
  y0 : 0 < y
  D0 : 0 < D
  g0 : 0 < g
  B0 : 0 < B
  tau0 : 0 < tau
  x0 : 0 < x
  hx : x = n - g * D
  ha : a = 1 + n + D
  hJ : J = (1 + x) * B + g * D
  ht : t = tau * D
  t1 : t < 1
  BD : B < 1 + D
  xn : x * n ≤ y
  H1 : x * n + (1 + x) * t ≤ y
  six : J / (n + B) * (y / (x + y) / n) + (D * tau) * (D * tau) / ((n + B) * n) ≤ tau
  c4 : J * y ≤ x * a * n
  r18 : J * (x * n + (1 + x) * t) ≤ a * x * n
  q16 : x * a * (1 + 1 / n) < (1 + g) * (1 - t) * (n + B - t * D / n)
  pb : (1 + n + D + D / n) * D < (1 - t) * (n + B - t * D / n)
  cpos : 0 ≤ n + B - t * D / n
  rA : y / (n + D + y) ≤ r
  rC : n / (n + 1) ≤ r
  r1 : r ≤ 1
  hXR : XR = x * a * (n / (n + D + y)) ∨ XR = x * a * n / y * (n / (n + 1))
  hw : w = x / (1 + x) * a
  qA : (1 - y) * (n / (n + D + y)) ≤ q
  qC : (1 - y) * (n * n / (y * (n + 1))) ≤ q
  tw : (n + B) * g ≤ B * x + XR - J * r + w * max 0 (B - q)
  sh : y < 1 → (n + B) * g ≤ B * x + max (XR - J * r) (B * (x * a * (1 + y / (1 - y)) - J / n * (y / (1 - y))))

theorem six_div {n y D B tau x J : ℝ} (n0 : 0 < n) (B0 : 0 < B)
    (h : J * y / (x + y) ≤ (n + B) * n * tau - (D * tau) ^ 2) :
    J / (n + B) * (y / (x + y) / n) + (D * tau) * (D * tau) / ((n + B) * n) ≤ tau := by
  have c0 : 0 < (n + B) * n := by positivity
  have e : J / (n + B) * (y / (x + y) / n) + (D * tau) * (D * tau) / ((n + B) * n)
      = (J * y / (x + y) + (D * tau) ^ 2) / ((n + B) * n) := by
    have : n + B ≠ 0 := by positivity
    rw [show J * y / (x + y) = J * (y / (x + y)) by ring]
    generalize y / (x + y) = z
    field_simp
  rw [e, div_le_iff₀ c0]; linarith

theorem twelve_div {n y B x a J Lv : ℝ} (L0 : 0 < Lv) :
    (x * a * n - J * y + x * a * max 0 (B * Lv - n * (1 - y)) / (1 + x)) / Lv
      = x * a * n / Lv - J * (y / Lv) + x / (1 + x) * a * max 0 (B - n * (1 - y) / Lv) := by
  have e : max 0 (B * Lv - n * (1 - y)) = Lv * max 0 (B - n * (1 - y) / Lv) := by
    rw [mul_max_of_nonneg _ _ L0.le, mul_zero]
    congr 1
    field_simp
  rw [e]
  generalize max 0 (B - n * (1 - y) / Lv) = m
  have : Lv ≠ 0 := L0.ne'
  rw [show x * a * (Lv * m) / (1 + x) = Lv * (x / (1 + x) * a * m) by ring]
  generalize x / (1 + x) * a * m = k
  field_simp

theorem pt_of_reduced {n y D g B tau : ℝ} (h : Reduced n y D g B tau) :
    ∃ x a J t r XR w q, Pt n y D g B tau x a J t r XR w q := by
  have n0 := h.n0
  have y0 := h.y0
  have y1 := h.y1
  have D0 := h.D0
  have B0 := h.B0
  have g0 := h.g_pos
  have x0 := h.x0
  have t1 := h.t_lt_one
  have q16 := h.q16
  have pb := h.pb
  have tw := h.twelve
  have sh := h.sharp
  dsimp only at tw sh
  have e : y * (1 + 1 / n) = y * (n + 1) / n := by field_simp
  have L0 : 0 < min (n + D + y) (y * (1 + 1 / n)) := lt_min (by linarith) (by positivity)
  have hL : min (n + D + y) (y * (1 + 1 / n)) = n + D + y ∨ min (n + D + y) (y * (1 + 1 / n)) = y * (1 + 1 / n) := by
    rcases min_cases (n + D + y) (y * (1 + 1 / n)) with h | h
    · exact .inl h.1
    · exact .inr h.1
  have lA := min_le_left (n + D + y) (y * (1 + 1 / n))
  have lC := min_le_right (n + D + y) (y * (1 + 1 / n))
  generalize min (n + D + y) (y * (1 + 1 / n)) = Lv at *
  rw [e] at lC hL
  have iA : 1 / (n + D + y) ≤ 1 / Lv := one_div_le_one_div_of_le L0 lA
  have iC : n / (y * (n + 1)) ≤ 1 / Lv := by
    have := one_div_le_one_div_of_le L0 lC
    rwa [one_div_div] at this
  have yL : y ≤ Lv := by
    rcases hL with h | h <;> rw [h]
    · linarith
    · rw [le_div_iff₀ n0]; linarith
  have y2 : 0 ≤ 1 - y := by linarith
  have cp : 0 < (n + B) * n - tau * D * D := by
    have : 0 < (n + D) * (1 + n) * D := by positivity
    exact pos_of_mul_pos_right (this.trans pb) (by linarith)
  have cn : n + B - tau * D * D / n = ((n + B) * n - tau * D * D) / n := by field_simp
  rw [twelve_div L0] at tw
  refine ⟨n - g * D, 1 + (n + D), _, tau * D, y / Lv, (n - g * D) * (1 + (n + D)) * n / Lv, _, n * (1 - y) / Lv,
    { n0 := n0, y0 := y0, D0 := D0, g0 := g0, B0 := B0, tau0 := h.tau0, x0 := x0, hx := rfl, ha := by ring, hJ := rfl, ht := rfl
      t1 := t1, BD := h.B_lt, xn := h.xn_le, H1 := h.H1, six := six_div n0 B0 h.six, c4 := h.c4
      r18 := h.eighteen, q16 := ?_, pb := ?_, cpos := ?_, rA := ?_, rC := ?_, r1 := ?_, hXR := ?_, hw := rfl
      qA := ?_, qC := ?_, tw := by linarith, sh := ?_ }⟩
  · rw [cn, show (n - g * D) * (1 + (n + D)) * (1 + 1 / n) = (1 + (n + D)) * (n - g * D) * (1 + n) / n by field_simp; ring,
      ← mul_div_assoc]
    exact div_lt_div_of_pos_right (by linarith) n0
  · rw [cn, show (1 + n + D + D / n) * D = (n + D) * (1 + n) * D / n by field_simp; ring, ← mul_div_assoc]
    exact div_lt_div_of_pos_right pb n0
  · rw [cn]; positivity
  · rw [div_eq_mul_one_div, div_eq_mul_one_div y Lv]; exact mul_le_mul_of_nonneg_left iA y0.le
  · rw [div_eq_mul_one_div y Lv, show n / (n + 1) = y * (n / (y * (n + 1))) by field_simp]
    exact mul_le_mul_of_nonneg_left iC y0.le
  · rw [div_le_one L0]; exact yL
  · rcases hL with h | h <;> rw [h]
    · left; ring
    · right; field_simp
  · have := mul_le_mul_of_nonneg_left iA (show 0 ≤ (1 - y) * n by positivity)
    calc _ = (1 - y) * n * (1 / (n + D + y)) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · have := mul_le_mul_of_nonneg_left iC (show 0 ≤ (1 - y) * n by positivity)
    calc _ = (1 - y) * n * (n / (y * (n + 1))) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · intro yy
    have y3 : 0 < 1 - y := by linarith
    have h1 := sh yy
    generalize (1 + (n - g * D)) * B + g * D = J at *
    generalize (n - g * D) * (1 + (n + D)) = X at *
    rw [show (X * n - J * y) / Lv = X * n / Lv - J * (y / Lv) by ring,
      show B * (X * n - J * y) / (n * (1 - y)) = B * (X * (1 + y / (1 - y)) - J / n * (y / (1 - y))) by
        field_simp; ring] at h1
    exact h1

/-- The point `(n, y, D, g, B)` lies in the box `X`. -/
structure In (X : Box) (n y D g B : ℝ) : Prop where
  n0 : L X.n0 n
  n1 : U X.n1 n
  y0 : L X.y0 y
  y1 : U X.y1 y
  D0 : L X.D0 D
  D1 : U X.D1 D
  g0 : L X.g0 g
  g1 : U X.g1 g
  B0 : L X.B0 B
  B1 : U X.B1 B

/-! ## Real inequalities -/

theorem xa_low {D g N E G : ℝ} (N0 : 0 < N) (D0 : 0 ≤ D) (DE : D ≤ E) (g0 : 0 ≤ g) (gG : g ≤ G)
    (c : N ≤ G * (1 + N)) : max 0 (N - G * E) * (1 + N + E) ≤ max 0 (N - g * D) * (1 + N + D) := by
  have E0 : 0 ≤ E := D0.trans DE
  have G0 : 0 ≤ G := g0.trans gG
  have p : 0 ≤ max 0 (N - g * D) := le_max_left _ _
  rcases max_cases 0 (N - G * E) with ⟨e, _⟩ | ⟨e, k⟩ <;> rw [e]
  · rw [zero_mul]; positivity
  · have h1 : N - G * D ≤ max 0 (N - g * D) :=
      le_trans (by have := mul_le_mul_of_nonneg_right gG D0; linarith) (le_max_right _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (by positivity))
    have h2 := mul_nonneg (sub_nonneg.2 DE) (show 0 ≤ G * (1 + N) - N + G * (D + E) by
      have : 0 ≤ G * (D + E) := by positivity
      linarith)
    linarith

theorem xa_mono {n D g N : ℝ} (N0 : 0 < N) (Nn : N ≤ n) (D0 : 0 ≤ D) (x0 : 0 < n - g * D) :
    max 0 (N - g * D) * (1 + N + D) ≤ (n - g * D) * (1 + n + D) :=
  mul_le_mul (max_le x0.le (by linarith)) (by linarith) (by linarith) x0.le

theorem xaQ_mono {n D g N : ℝ} (N0 : 0 < N) (Nn : N ≤ n) (D0 : 0 ≤ D) (g0 : 0 ≤ g) (x0 : 0 < n - g * D) :
    max 0 (N - g * D) * (1 + N + D) * (1 + 1 / N) ≤ (n - g * D) * (1 + n + D) * (1 + 1 / n) := by
  have n0 : 0 < n := N0.trans_le Nn
  have e1 : max 0 (N - g * D) * (1 + N + D) * (1 + 1 / N) = max 0 (N - g * D) / N * ((1 + N + D) * (1 + N)) := by
    field_simp; ring
  have e2 : (n - g * D) * (1 + n + D) * (1 + 1 / n) = (n - g * D) / n * ((1 + n + D) * (1 + n)) := by
    field_simp; ring
  rw [e1, e2]
  refine mul_le_mul ?_ (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) (by positivity) (by positivity)
  rw [div_le_div_iff₀ N0 n0]
  have h := mul_nonneg (mul_nonneg g0 D0) (sub_nonneg.2 Nn)
  rcases max_cases 0 (N - g * D) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · rw [zero_mul]; positivity
  · linarith

theorem xa_high {n D g N E G : ℝ} (n0 : 0 < n) (nN : n ≤ N) (E0 : 0 ≤ E) (ED : E ≤ D) (G0 : 0 ≤ G) (Gg : G ≤ g)
    (x0 : 0 < n - g * D) (c : N ≤ G * (1 + N + (E + E))) : (n - g * D) * (1 + n + D) ≤ (N - G * E) * (1 + N + E) := by
  have h1 : (n - g * D) * (1 + n + D) ≤ (N - G * D) * (1 + N + D) :=
    mul_le_mul (by have := mul_le_mul_of_nonneg_right Gg (E0.trans ED); linarith) (by linarith) (by linarith)
      (by have := mul_le_mul_of_nonneg_right Gg (E0.trans ED); linarith)
  have h2 := mul_nonneg (sub_nonneg.2 ED) (show 0 ≤ G * (1 + N) - N + G * (D + E) by
    have := mul_le_mul_of_nonneg_left (show E + E ≤ D + E by linarith) G0
    linarith)
  linarith

/-- `J / (n + B)` increases with `B`. -/
theorem jc_B {n B x h b : ℝ} (n0 : 0 < n) (x0 : 0 < x) (hx : x = n - h) (b0 : 0 ≤ b) (bB : b ≤ B) :
    ((1 + x) * b + h) / (n + b) ≤ ((1 + x) * B + h) / (n + B) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have := mul_nonneg (sub_nonneg.2 bB) (show 0 ≤ (1 + x) * n - h by
    have := mul_pos x0 n0
    linarith)
  linarith

theorem jc_low {n h b N : ℝ} (n0 : 0 < n) (nN : n ≤ N) (h0 : 0 ≤ h) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    (b * (1 + N) + h * (1 - b)) / (N + b) ≤ ((1 + (n - h)) * b + h) / (n + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have := mul_nonneg (sub_nonneg.2 nN) (mul_nonneg (sub_nonneg.2 b1) (add_nonneg b0 h0))
  linarith

theorem jc_high {n h b N : ℝ} (N0 : 0 < N) (Nn : N ≤ n) (h0 : 0 ≤ h) (b1 : 1 ≤ b) (p : 0 ≤ (1 + (n - h)) * b + h) :
    max 0 (b * (1 + N) - h * (b - 1)) / (N + b) ≤ ((1 + (n - h)) * b + h) / (n + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  rcases max_cases 0 (b * (1 + N) - h * (b - 1)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · rw [zero_mul]; exact mul_nonneg p (by linarith)
  · have := mul_nonneg (sub_nonneg.2 Nn) (mul_nonneg (sub_nonneg.2 b1) (show 0 ≤ b + h by linarith))
    linarith

/-- A concave function that is positive at the two ends of an interval. -/
theorem concave_pos {A E w q u v B : ℝ} (w0 : 0 ≤ w) (uB : u ≤ B) (Bv : B ≤ v)
    (hu : 0 < A * u + E - w * max 0 (u - q)) (hv : 0 < A * v + E - w * max 0 (v - q)) :
    0 < A * B + E - w * max 0 (B - q) := by
  rcases eq_or_lt_of_le (uB.trans Bv) with e | uv
  · have : B = u := le_antisymm (by linarith) uB
    rwa [this]
  have h1 := mul_nonneg (sub_nonneg.2 uB) (le_max_left 0 (v - q))
  have h2 := mul_nonneg (sub_nonneg.2 Bv) (le_max_left 0 (u - q))
  have h3 := mul_le_mul_of_nonneg_left (le_max_right 0 (v - q)) (sub_nonneg.2 uB)
  have h4 := mul_le_mul_of_nonneg_left (le_max_right 0 (u - q)) (sub_nonneg.2 Bv)
  have m : (v - u) * max 0 (B - q) ≤ (B - u) * max 0 (v - q) + (v - B) * max 0 (u - q) := by
    rcases max_cases 0 (B - q) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have m2 := mul_le_mul_of_nonneg_left m w0
  have p1 := mul_nonneg (sub_nonneg.2 uB) hv.le
  have p2 := mul_nonneg (sub_nonneg.2 Bv) hu.le
  have p3 : 0 < (B - u) * (A * v + E - w * max 0 (v - q)) + (v - B) * (A * u + E - w * max 0 (u - q)) := by
    rcases eq_or_lt_of_le uB with e | l
    · have := mul_pos (show 0 < v - B by linarith) hu
      linarith
    · have := mul_pos (show 0 < B - u by linarith) hv
      linarith
  refine pos_of_mul_pos_right (a := v - u) (lt_of_lt_of_le p3 ?_) (by linarith)
  linarith

theorem linear_pos {A E u v B : ℝ} (uB : u ≤ B) (Bv : B ≤ v) (hu : 0 < A * u + E) (hv : 0 < A * v + E) : 0 < A * B + E := by
  have := concave_pos (A := A) (E := E) (w := 0) (q := 0) le_rfl uB Bv (by linarith) (by linarith)
  linarith

/-- A quadratic function with nonpositive leading coefficient that is positive at the two ends of an interval. -/
theorem quad_pos {A P Q u v D : ℝ} (Q0 : 0 ≤ Q) (uD : u ≤ D) (Dv : D ≤ v) (hu : 0 < A + P * u - Q * u * u)
    (hv : 0 < A + P * v - Q * v * v) : 0 < A + P * D - Q * D * D := by
  have h := linear_pos (A := P - Q * (u + v)) (E := A + Q * u * v) uD Dv (by linarith) (by linarith)
  have := mul_nonneg Q0 (mul_nonneg (sub_nonneg.2 uD) (sub_nonneg.2 Dv))
  linarith

/-! ## Instances of the hypotheses -/

/-- The hypotheses of `xa_low`. -/
example : ∃ D g N E G : ℝ, 0 < N ∧ 0 ≤ D ∧ D ≤ E ∧ 0 ≤ g ∧ g ≤ G ∧ N ≤ G * (1 + N) := ⟨0, 1, 1, 1/10, 1, by norm_num⟩
/-- The hypotheses of `xa_mono` and `xaQ_mono`. -/
example : ∃ n D g N : ℝ, 0 < N ∧ N ≤ n ∧ 0 ≤ D ∧ 0 ≤ g ∧ 0 < n - g * D := ⟨1, 1/10, 1, 1/2, by norm_num⟩
/-- The hypotheses of `xa_high`. -/
example : ∃ n D g N E G : ℝ, 0 < n ∧ n ≤ N ∧ 0 ≤ E ∧ E ≤ D ∧ 0 ≤ G ∧ G ≤ g ∧ 0 < n - g * D ∧ N ≤ G * (1 + N + (E + E)) :=
  ⟨1, 1/10, 1, 1, 0, 1, by norm_num⟩
/-- The hypotheses of `jc_B`, `jc_low` and `jc_high` (with `N` above, then below `n`). -/
example : ∃ n B x h b N M : ℝ, 0 < n ∧ 0 < x ∧ x = n - h ∧ 0 ≤ h ∧ 1 ≤ b ∧ b ≤ 1 ∧ b ≤ B ∧ n ≤ N ∧ 0 < M ∧ M ≤ n ∧
    0 ≤ (1 + (n - h)) * b + h := ⟨1, 1, 1/2, 1/2, 1, 2, 1/2, by norm_num⟩
/-- The hypotheses of `concave_pos`, `linear_pos` and `quad_pos`. -/
example : ∃ A E w q u v B : ℝ, 0 ≤ w ∧ u ≤ B ∧ B ≤ v ∧ 0 < A * u + E - w * max 0 (u - q) ∧ 0 < A * v + E - w * max 0 (v - q) ∧
    0 < A * u + E ∧ 0 < A * v + E ∧ 0 < E + A * u - w * u * u ∧ 0 < E + A * v - w * v * v :=
  ⟨0, 2, 1, 0, 0, 1, 1/2, by norm_num⟩

/-! ## The bounds -/

section bounds
variable {X : Box} {n y D g B tau x a J t r XR w q : ℝ} (p : Pt n y D g B tau x a J t r XR w q) (b : In X n y D g B)
  (z : 0 < X.n0)
include p b

omit p in
theorem hl_ok : L (hl X) (g * D) := L_mL b.g0 b.D0
omit p in
theorem hh_ok : U (hh X) (g * D) := U_mU b.g1 b.D1
omit p b in
theorem hh_ok' : U (hh X) ((X.g1 : ℝ) / 16777216 * ((X.D1 : ℝ) / 16777216)) := U_mU (U_self _) (U_self _)

theorem xl_ok : L (xl X) x := by
  rw [p.hx]; exact L_sub b.n0 (hh_ok b) (by rw [← p.hx]; exact p.x0.le)
theorem x1_ok : U (x1 X) x := by
  rw [p.hx]; exact U_sub b.n1 (hl_ok b) (by rw [← p.hx]; exact p.x0.le)
include z in
theorem xh_ok : U (xh X) x :=
  U_mn (x1_ok p b) ((U_dU b.y1 b.n0 z).mono p.x0.le (by rw [le_div_iff₀ p.n0]; exact p.xn))
theorem ah_ok : U (ah X) a := by rw [p.ha]; exact U_add (U_add U_one b.n1) b.D1

/-- The lower bound of `x a` holds at the least `n`. -/
theorem xaL_ok' : L (xaL X) (max 0 ((X.n0 : ℝ) / 16777216 - g * D) * (1 + (X.n0 : ℝ) / 16777216 + D)) := by
  have N0 : (0:ℝ) ≤ (X.n0 : ℝ) / 16777216 := by positivity
  refine cond_cases (P := fun c => L c _) _ (fun e => ?_) (fun _ => ?_)
  · rcases N0.eq_or_lt with N1 | N1
    · have : X.n0 = 0 := by
        have : (X.n0 : ℝ) = 0 := by linarith
        exact_mod_cast this
      have e2 : xl X = 0 := by unfold xl; rw [this]; simp
      have e3 : ∀ k, mL 0 k = 0 := fun k => by unfold mL; rw [Nat.mul_eq, zero_mul]; rfl
      rw [e2, e3]
      exact L_zero (mul_nonneg (le_max_left _ _) (by have := p.D0; linarith))
    · refine (L_mL (L_subMax (L_self X.n0) hh_ok') (L_add (L_add L_one (L_self X.n0)) (L_self X.D1))).mono ?_
      refine xa_low N1 p.D0.le b.D1.le p.g0.le b.g1.le ?_
      have h1 : U X.n0 ((X.n0 : ℝ) / 16777216) := U_self _
      exact le_of_ble e h1 (L_mL (L_self X.g1) (L_add L_one (L_self X.n0)))
  · exact L_mL (L_subMax (L_self X.n0) (hh_ok b)) (L_add (L_add L_one (L_self X.n0)) b.D0)

omit p b in
include z in
theorem N_pos : 0 < (X.n0 : ℝ) / 16777216 := by
  have : (0:ℝ) < X.n0 := by exact_mod_cast z
  positivity

include z in
theorem Ql_ok : L (Ql X) (x * a * (1 + 1 / n)) := by
  have N0 := N_pos z
  refine (L_mL (xaL_ok' p b) (L_add L_one (L_dL L_one (U_self X.n0) N0))).mono ?_
  rw [p.hx, p.ha]
  exact xaQ_mono N0 b.n0.le p.D0.le p.g0.le (by rw [← p.hx]; exact p.x0)

omit b in
theorem a_pos : 0 < a := by rw [p.ha]; have := p.n0; have := p.D0; linarith
omit b in
theorem xa_pos : 0 < x * a := mul_pos p.x0 (a_pos p)

include z in
theorem xaU_ok : U (xaU X) (x * a) := by
  have h := U_mU (xh_ok p b z) (ah_ok p b)
  refine cond_cases (P := fun c => U c _) _ (fun e => U_mn h ?_) (fun _ => h)
  have c : (X.n1 : ℝ) / 16777216 ≤ (X.g0 : ℝ) / 16777216 * (1 + (X.n1 : ℝ) / 16777216
      + ((X.D0 : ℝ) / 16777216 + (X.D0 : ℝ) / 16777216)) :=
    le_of_ble e (U_self X.n1) (L_mL (L_self X.g0) (L_add (L_add L_one (L_self X.n1)) (L_add (L_self X.D0) (L_self X.D0))))
  have x0 : 0 < n - g * D := by rw [← p.hx]; exact p.x0
  have k := xa_high p.n0 b.n1.le (by positivity) b.D0.le (by positivity) b.g0.le x0 c
  rw [← p.hx, ← p.ha] at k
  have k0 : 0 ≤ (X.n1 : ℝ) / 16777216 - (X.g0 : ℝ) / 16777216 * ((X.D0 : ℝ) / 16777216) := by
    have := mul_le_mul b.g0.le b.D0.le (by positivity) p.g0.le
    have := b.n1.le
    linarith
  exact (U_mU (U_sub (U_self X.n1) (L_mL (L_self X.g0) (L_self X.D0)) k0)
    (U_add (U_add U_one (U_self X.n1)) (U_self X.D0))).mono (xa_pos p).le k

theorem J_B : (1 + x) * ((X.B0 : ℝ) / 16777216) + g * D ≤ J := by
  rw [p.hJ]
  have := mul_le_mul_of_nonneg_left b.B0.le (show 0 ≤ 1 + x by have := p.x0; linarith)
  linarith

theorem Jl_ok : L (Jl X) J := by
  have x0 := p.x0
  have g0 := mul_pos p.g0 p.D0
  have B0 : 0 ≤ (X.B0 : ℝ) / 16777216 := by positivity
  refine L.mono ?_ (J_B p b)
  refine cond_cases (P := fun c => L c _) _ (fun e => ?_) (fun e => ?_)
  · have e1 : (X.B0 : ℝ) / 16777216 ≤ 1 := by have := of_ble e; push_cast at this; linarith
    refine (L_add (L_mL (L_self X.B0) (L_add L_one b.n0)) (L_mL (hl_ok b) (L_sub L_one (U_self X.B0) (by linarith)))).mono ?_
    rw [p.hx]; linarith
  · have e1 : 1 ≤ (X.B0 : ℝ) / 16777216 := by have := of_ble_false e; push_cast at this; linarith
    have k : (X.B0 : ℝ) / 16777216 * (1 + n) - g * D * ((X.B0 : ℝ) / 16777216 - 1)
        = (1 + x) * ((X.B0 : ℝ) / 16777216) + g * D := by rw [p.hx]; ring
    rw [← k]
    exact L_sub (L_mL (L_self X.B0) (L_add L_one b.n0)) (U_mU (hh_ok b) (U_sub (U_self X.B0) L_one (by linarith)))
      (by rw [k]; positivity)

include z in
theorem Jc_ok : L (Jc X) (J / (n + B)) := by
  have x0 := p.x0
  have g0 := mul_pos p.g0 p.D0
  have n0 := p.n0
  have B0 : 0 ≤ (X.B0 : ℝ) / 16777216 := by positivity
  have h := jc_B n0 x0 p.hx B0 b.B0.le
  rw [← p.hJ] at h
  refine L.mono ?_ h
  refine cond_cases (P := fun c => L c _) _ (fun e => ?_) (fun e => ?_)
  · have e1 : (X.B0 : ℝ) / 16777216 ≤ 1 := by have := of_ble e; push_cast at this; linarith
    have n1 := b.n1.le
    refine (L_dL (L_add (L_mL (L_self X.B0) (L_add L_one (L_self X.n1)))
      (L_mL (hl_ok b) (L_sub L_one (U_self X.B0) (by linarith)))) (U_add (U_self X.n1) (U_self X.B0)) (by linarith)).mono ?_
    rw [p.hx]
    exact jc_low n0 n1 g0.le B0 e1
  · have e1 : 1 ≤ (X.B0 : ℝ) / 16777216 := by have := of_ble_false e; push_cast at this; linarith
    have N0 := N_pos z
    have k : L (Jl X) (max 0 ((X.B0 : ℝ) / 16777216 * (1 + (X.n0 : ℝ) / 16777216) - g * D * ((X.B0 : ℝ) / 16777216 - 1))) := by
      unfold Jl
      rw [e, Bool.cond_false]
      exact L_subMax (L_mL (L_self X.B0) (L_add L_one (L_self X.n0))) (U_mU (hh_ok b) (U_sub (U_self X.B0) L_one (by linarith)))
    refine (L_dL k (U_add (U_self X.n0) (U_self X.B0)) (by linarith)).mono ?_
    rw [p.hx]
    refine jc_high N0 b.n0.le g0.le e1 ?_
    rw [← p.hx]; positivity

include z in
theorem t1_ok : L (t1 X) (J / (n + B) * (y / (x + y) / n)) := by
  have x0 := p.x0
  have n0 := p.n0
  have y0 := p.y0
  refine L_mL (Jc_ok p b z) (L_mx ?_ ?_)
  · have Y0 : 0 ≤ (X.y0 : ℝ) / 16777216 := by positivity
    refine (L_dL (L_dL (L_self X.y0) (U_add (xh_ok p b z) (U_self X.y0)) (by linarith)) b.n1 n0).mono ?_
    refine div_le_div_of_nonneg_right ?_ n0.le
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := mul_le_mul_of_nonneg_right b.y0.le x0.le
    linarith
  · refine (L_dL L_one (U_add U_one b.n1) (by linarith)).mono ?_
    rw [div_div, div_le_div_iff₀ (by linarith) (by positivity)]
    have := p.xn
    linarith

include z in
theorem tl_ok : L (tl X) tau := by
  have n0 := p.n0
  have B0 := p.B0
  have h := t1_ok p b z
  have six := p.six
  have h1 : L (t1 X) tau := h.mono (by
    have : 0 ≤ D * tau * (D * tau) / ((n + B) * n) := by have := p.D0; have := p.tau0; positivity
    linarith)
  have e : L (e1 X) (D * tau) := L_mL b.D0 h1
  exact (L_add h (L_dL (L_mL e e) (U_mU (U_add b.n1 b.B1) b.n1) (by positivity))).mono six

include z in
theorem sl_ok : L (sl X) t := by rw [p.ht]; exact L_mL (tl_ok p b z) b.D0

theorem rl_ok : L (rl X) r := by
  have n0 := p.n0
  have y0 := p.y0
  have D0 := p.D0
  have Y0 : 0 ≤ (X.y0 : ℝ) / 16777216 := by positivity
  have N0 : 0 ≤ (X.n0 : ℝ) / 16777216 := by positivity
  refine L_mx ?_ ?_
  · refine (L_dL (L_self X.y0) (U_add (U_add b.n1 b.D1) (U_self X.y0)) (by linarith)).mono (le_trans ?_ p.rA)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := mul_le_mul_of_nonneg_right b.y0.le (show 0 ≤ n + D by linarith)
    linarith
  · refine (L_dL (L_self X.n0) (U_add (U_self X.n0) U_one) (by linarith)).mono (le_trans ?_ p.rC)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := b.n0.le
    linarith

omit p in
include z in
theorem n1_pos : 0 < X.n1 := by
  have h : (X.n0 : ℝ) ≤ X.n1 := b.n0.trans b.n1.2
  exact lt_of_lt_of_le z (by exact_mod_cast h)

include z in
theorem XA_ok : U (XA X) XR := by
  have n0 := p.n0
  have y0 := p.y0
  have D0 := p.D0
  have xa := xaU_ok p b z
  have xa0 := xa_pos p
  have n1 := b.n1.le
  have m1 := n1_pos b z
  have N1 : 0 < (X.n1 : ℝ) / 16777216 := n0.trans_le n1
  rcases p.hXR with h | h
  · refine U_mx (.inl ?_) h
    refine U_mU xa ((U_dU (U_self X.n1) (L_add (L_add (L_self X.n1) b.D0) b.y0) ?_).mono (by positivity) ?_)
    · exact Nat.lt_of_lt_of_le m1 (by simp only [Nat.add_eq]; omega)
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have := mul_le_mul_of_nonneg_right n1 (show 0 ≤ D + y by linarith)
      linarith
  · refine U_mx (.inr ?_) h
    have k : x * a * n / y ≤ a := by
      rw [div_le_iff₀ y0]
      have := mul_le_mul_of_nonneg_left p.xn (a_pos p).le
      linarith
    have k1 : U (ah X) (x * a * n / y) := (ah_ok p b).mono (by positivity) k
    refine U_mU ?_ ((U_dU (U_self X.n1) (L_add (L_self X.n1) L_one) ?_).mono (by positivity) ?_)
    · refine cond_cases (P := fun c => U c _) _ (fun _ => k1) (fun e => U_mn k1 ?_)
      refine U_dU (U_mU xa b.n1) b.y0 ?_
      by_contra c
      rw [Nat.ble_eq_true_of_le (not_lt.1 c)] at e
      cases e
    · exact Nat.lt_of_lt_of_le m1 (by simp only [Nat.add_eq]; omega)
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith

omit b in
theorem w_pos : 0 ≤ w := by
  have x0 := p.x0
  have := a_pos p
  rw [p.hw]; positivity

include z in
theorem Wh_ok : U (Wh X) w := by
  have x0 := p.x0
  have xb := xh_ok p b z
  have x2 := xb.le
  have a0 := a_pos p
  refine U_mn ?_ ?_
  · rw [p.hw]
    refine U_mU ((U_dU (U_self (xh X)) (L_add L_one (L_self (xh X))) ?_).mono (by positivity) ?_) (ah_ok p b)
    · simp only [Nat.add_eq]; omega
    · rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  · rw [p.hw, div_mul_eq_mul_div]
    refine U_dU (xaU_ok p b z) (L_add L_one (xl_ok p b)) ?_
    simp only [Nat.add_eq]; omega

theorem ql_ok (y1 : y ≤ 1) : L (ql X) q := by
  have n0 := p.n0
  have y0 := p.y0
  have D0 := p.D0
  have N0 : 0 ≤ (X.n0 : ℝ) / 16777216 := by positivity
  have n1 := b.n0.le
  have y2 : 0 ≤ 1 - y := by linarith
  have s := L_sub L_one b.y1 y2
  have h : ∀ {c k}, L c k → (1 - y) * k ≤ q → L (mL (Nat.sub 16777216 X.y1) c) q := fun h k => (L_mL s h).mono k
  refine cond_cases (P := fun c => L (mL (Nat.sub 16777216 X.y1) c) q) _ (fun _ => ?_) (fun _ => ?_)
  · refine h (L_dL (L_mL (L_self X.n0) (L_self X.n0)) (U_mU b.y1 (U_add (U_self X.n0) U_one)) (by positivity)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ y2) p.qC
    generalize (X.n0 : ℝ) / 16777216 = N at *
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul n1 n1 N0 n0.le
    have h2 := mul_le_mul_of_nonneg_left n1 (show 0 ≤ N * n by positivity)
    have h3 := mul_le_mul_of_nonneg_left (show N * N + N * n * N ≤ n * n + N * n * n by linarith) y0.le
    linarith
  · refine h (L_dL (L_self X.n0) (U_add (U_add (U_self X.n0) b.D1) b.y1) (by linarith)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left ?_ y2) p.qA
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := mul_le_mul_of_nonneg_right n1 (show 0 ≤ D + y by linarith)
    linarith

include z in
theorem Cu_ok : U (Cu X) (n + B - t * D / n) :=
  U_sub (U_add b.n1 b.B1) (L_dL (L_mL (sl_ok p b z) b.D0) b.n1 p.n0) p.cpos

include z in
theorem ms_ok : U (Nat.sub 16777216 (sl X)) (1 - t) := U_sub U_one (sl_ok p b z) (by have := p.t1; linarith)

theorem mr_ok : U (Nat.sub 16777216 (rl X)) (1 - r) := U_sub U_one (rl_ok p b) (by have := p.r1; linarith)

/-! ## The tests -/

theorem testB_ok (h : testB X = true) : False := by
  have := le_of_ble h (U_add U_one b.D1) b.B0
  have := p.BD
  linarith

include z in
theorem testQ16_ok (h : testQ16 X = true) : False := by
  have := le_of_ble h (U_mU (U_mU (U_add U_one b.g1) (ms_ok p b z)) (Cu_ok p b z)) (Ql_ok p b z)
  have := p.q16
  linarith

include z in
theorem testPb_ok (h : testPb X = true) : False := by
  have := le_of_ble h (U_mU (ms_ok p b z) (Cu_ok p b z))
    (L_mL (L_add (L_add (L_add L_one b.n0) b.D0) (L_dL b.D0 b.n1 p.n0)) b.D0)
  have := p.pb
  linarith

include z in
theorem testC4_ok (h : testC4 X = true) : False := by
  have := lt_of_blt h (U_mU (xaU_ok p b z) b.n1) (L_mL (Jl_ok p b) b.y0)
  have := p.c4
  linarith

include z in
theorem test18_ok (h : test18 X = true) : False := by
  have n0 := p.n0
  have x0 := p.x0
  have h1 := lt_of_blt h (ah_ok p b) (L_mL (Jl_ok p b) (L_add L_one (L_mL (L_dL (sl_ok p b z) b.n1 n0)
    (L_add L_one (L_dL L_one (xh_ok p b z) x0)))))
  have h2 := mul_lt_mul_of_pos_right h1 (mul_pos x0 n0)
  have e : J * (1 + t / n * (1 + 1 / x)) * (x * n) = J * (x * n + (1 + x) * t) := by field_simp; ring
  rw [e] at h2
  have := p.r18
  linarith

omit p in
theorem G_ok {d : ℕ} (h : G X d = true) : 0 < ((X.n0 : ℝ) / 16777216 * ((X.n0 : ℝ) / 16777216) - y)
    + ((tl X : ℝ) / 16777216 * (1 + (X.n0 : ℝ) / 16777216) - g * ((X.n0 : ℝ) / 16777216)) * ((d : ℝ) / 16777216)
    - g * ((tl X : ℝ) / 16777216) * ((d : ℝ) / 16777216) * ((d : ℝ) / 16777216) := by
  have := lt_of_blt h (U_add b.y1 (U_mU (U_mU b.g1 (U_self d)) (U_add (U_self X.n0) (U_mU (U_self (tl X)) (U_self d)))))
    (L_add (L_mL (L_self X.n0) (L_self X.n0)) (L_mL (L_mL (L_self (tl X)) (L_self d)) (L_add L_one (L_self X.n0))))
  linarith

include z in
theorem testH1_ok (h : testH1 X = true) : False := by
  obtain ⟨h1, h2⟩ := both_true h
  have g0 := p.g0
  have D0 := p.D0
  have x0 := p.x0
  have T := (tl_ok p b z).le
  have N := b.n0.le
  have T0 : 0 ≤ (tl X : ℝ) / 16777216 := by positivity
  have N0 : 0 ≤ (X.n0 : ℝ) / 16777216 := by positivity
  have h3 := quad_pos (mul_nonneg g0.le T0) b.D0.le b.D1.le (G_ok b h1) (G_ok b h2)
  have H := p.H1
  have hx := p.hx
  rw [p.ht] at H
  generalize (tl X : ℝ) / 16777216 = T' at *
  generalize (X.n0 : ℝ) / 16777216 = N' at *
  have k1 : N' - g * D ≤ x := by linarith
  have k2 := mul_le_mul_of_nonneg_left N x0.le
  have k3 := mul_le_mul_of_nonneg_right k1 N0
  have k4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right T D0.le) (show 0 ≤ 1 + x by linarith)
  have k5 := mul_le_mul_of_nonneg_right k1 (mul_nonneg T0 D0.le)
  linarith

include z in
/-- The row (12) at `B = β`: the number `v ≥ 0` stands for `w` or for 0. -/
theorem F_ok {β W : ℕ} {v : ℝ} (hW : U W v) (y1 : y ≤ 1) (h : F X β W = true) :
    0 < (g + r - x * (1 - r)) * ((β : ℝ) / 16777216) + (n * g + g * D * r - XR) - v * max 0 ((β : ℝ) / 16777216 - q) := by
  have := lt_of_blt h (U_add (U_add (U_mU (U_mU (U_self β) (xh_ok p b z)) (mr_ok p b)) (XA_ok p b z))
      (U_mU hW (U_subMax (U_self β) (ql_ok p b y1))))
    (L_add (L_mL (L_add b.n0 (L_self β)) b.g0) (L_mL (L_add (L_self β) (hl_ok b)) (rl_ok p b)))
  linarith

include z in
theorem test12_ok (y1 : y ≤ 1) (h : test12 X = true) : False := by
  obtain ⟨h1, h2⟩ := both_true h
  have hW := Wh_ok p b z
  have h3 := concave_pos (w_pos p) b.B0.le b.B1.le (F_ok p b z hW y1 h1) (F_ok p b z hW y1 h2)
  have := p.tw
  rw [p.hJ] at this
  linarith

include z in
theorem F2_ok {β : ℕ} (y1 : X.y1 < 16777216) (h : F2 X β = true) :
    0 < (g - x - x * a * (1 + y / (1 - y)) + J / n * (y / (1 - y))) * ((β : ℝ) / 16777216) + n * g := by
  have n0 := p.n0
  have y0 := p.y0
  have hj := L_dL (Jl_ok p b) b.n1 n0
  have hx := xaU_ok p b z
  have yy : 0 < 1 - y := by
    have e : (X.y1 : ℝ) < 16777216 := by exact_mod_cast y1
    have := b.y1.2
    linarith
  have h0 : U (mU β (Nat.add (xh X) (xaU X))) ((β : ℝ) / 16777216 * (x + x * a)) := U_mU (U_self β) (U_add (xh_ok p b z) hx)
  have hg := L_mL (L_add b.n0 (L_self β)) b.g0
  unfold F2 at h
  rcases e : Nat.ble (xaU X) (dL (Jl X) X.n1) with _ | _ <;> rw [e] at h
  · rw [Bool.cond_false] at h
    have hv : U (dU X.y1 (Nat.sub 16777216 X.y1)) (y / (1 - y)) :=
      U_dU b.y1 (L_sub L_one b.y1 yy.le) (Nat.sub_pos_of_lt y1)
    have k := lt_of_blt h (U_add h0 (U_mU (U_self β) (U_mU hv (U_subMax hx hj)))) hg
    have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right 0 (x * a - J / n)) hv.1)
      (show 0 ≤ (β : ℝ) / 16777216 by positivity)
    linarith
  · rw [Bool.cond_true] at h
    have hv : L (dL X.y0 (Nat.sub 16777216 X.y0)) (y / (1 - y)) := by
      have Y := b.y0.le
      refine (L_dL (L_self X.y0) (U_sub U_one (L_self X.y0) (by linarith)) (by linarith)).mono ?_
      rw [div_le_div_iff₀ (by linarith) yy]
      linarith
    have k := lt_of_blt h h0 (L_add hg (L_mL (L_self β) (L_mL hv (L_sub hj hx (by
      have := le_of_ble e hx hj
      linarith)))))
    linarith

include z in
theorem testSharp_ok (h : testSharp X = true) : False := by
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨h2, h⟩ := both_true h
  obtain ⟨h3, h⟩ := both_true h
  obtain ⟨h4, h5⟩ := both_true h
  have h6 : X.y1 < 16777216 := Nat.le_of_ble_eq_true h1
  have yy : y < 1 := by
    have e : (X.y1 : ℝ) < 16777216 := by exact_mod_cast h6
    have := b.y1.2
    linarith
  have k1 := linear_pos (A := g + r - x * (1 - r)) (E := n * g + g * D * r - XR) b.B0.le b.B1.le (by have := F_ok p b z U_zero yy.le h2; linarith)
    (by have := F_ok p b z U_zero yy.le h3; linarith)
  have k2 := linear_pos b.B0.le b.B1.le (F2_ok p b z h6 h4) (F2_ok p b z h6 h5)
  have s := p.sh yy
  rcases max_cases (XR - J * r) (B * (x * a * (1 + y / (1 - y)) - J / n * (y / (1 - y)))) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at s
  · rw [p.hJ] at s; linarith
  · linarith

include z in
theorem test12Q_ok (y1 : y ≤ 1) (h : test12Q X = true) : False := by
  have n0 := p.n0
  have t1 : 0 < 1 - t := by have := p.t1; linarith
  have h1 := le_of_ble h (U_add (U_add (U_add b.n1 (U_mU (U_mU b.B1 (U_add U_one (xh_ok p b z))) (mr_ok p b))) (XA_ok p b z))
      (U_mU (Wh_ok p b z) (U_subMax b.B1 (ql_ok p b y1))))
    (L_add (L_add (L_dL (Ql_ok p b z) (ms_ok p b z) t1) (L_dL (L_mL (L_mL (L_add L_one b.g0) (sl_ok p b z)) b.D0) b.n1 n0))
      (L_mL (hl_ok b) (rl_ok p b)))
  have h2 : x * a * (1 + 1 / n) / (1 - t) < (1 + g) * (n + B - t * D / n) := by
    rw [div_lt_iff₀ t1]
    have := p.q16
    linarith
  have h3 := p.tw
  rw [p.hJ] at h3
  have e : (1 + g) * t * D / n = (1 + g) * (t * D / n) := by ring
  rw [e] at h1
  linarith

include z in
theorem leaf_ok (y1 : y ≤ 1) {k : ℕ} (h : leaf k X = true) : False := by
  revert h
  unfold leaf
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => testQ16_ok p b z) (fun _ => ?_)
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => test12Q_ok p b z y1) (fun _ => ?_)
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => testSharp_ok p b z) (fun _ => ?_)
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => test12_ok p b z y1) (fun _ => ?_)
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => testH1_ok p b z) (fun _ => ?_)
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => testPb_ok p b z) (fun _ => ?_)
  refine cond_cases (P := fun c => c = true → False) _ (fun _ => test18_ok p b z) (fun _ => ?_)
  exact cond_cases (P := fun c => c = true → False) _ (fun _ => testC4_ok p b z) (fun _ => testB_ok p b)

omit p in
theorem cut_ok (v f : ℕ) : In (low v f X) n y D g B ∨ In (high v f X) n y D g B := by
  have two : ∀ (m : ℕ) {s : ℝ}, 0 ≤ s → U m s ∨ L m s := fun m s s0 => by
    rcases le_total (16777216 * s) m with h | h
    · exact .inl ⟨s0, h⟩
    · exact .inr h
  unfold low high
  rcases Nat.beq v 1 with _ | _
  · rcases Nat.beq v 2 with _ | _
    · rcases Nat.beq v 3 with _ | _
      · rcases Nat.beq v 4 with _ | _
        · exact (two (cut X.B0 X.B1 f) b.B0.pos).imp (fun h => { b with B1 := h }) (fun h => { b with B0 := h })
        · exact (two (cut X.g0 X.g1 f) b.g0.pos).imp (fun h => { b with g1 := h }) (fun h => { b with g0 := h })
      · exact (two (cut X.D0 X.D1 f) b.D0.pos).imp (fun h => { b with D1 := h }) (fun h => { b with D0 := h })
    · exact (two (cut X.y0 X.y1 f) b.y0.pos).imp (fun h => { b with y1 := h }) (fun h => { b with y0 := h })
  · exact (two (cut X.n0 X.n1 f) b.n0.pos).imp (fun h => { b with n1 := h }) (fun h => { b with n0 := h })

end bounds

/-- **Soundness**: if the test of a cover succeeds, then no solution lies in one of the boxes. -/
theorem run_sound {n y D g B tau : ℝ} (h : Reduced n y D g B tau) :
    ∀ (m c : ℕ) (s : List Box), run m c s = true → ∀ X ∈ s, ¬ In X n y D g B := by
  obtain ⟨x, a, J, t, r, XR, w, q, p⟩ := pt_of_reduced h
  intro m
  induction m with
  | zero =>
    intro c s e X hX
    have : s = [] := by simpa [run] using e
    rw [this] at hX
    cases hX
  | succ m ih =>
    intro c s e X hX b
    match s with
    | [] => cases hX
    | Y :: s =>
      unfold run at e
      dsimp only at e
      rcases e1 : Nat.blt (Nat.mod c 128) 16 with _ | _ <;> rw [e1] at e
      · rw [Bool.cond_false] at e
        have i := ih _ _ e
        rcases List.mem_cons.1 hX with rfl | hX
        · rcases cut_ok b (Nat.div (Nat.mod c 128) 16) (Nat.mod (Nat.mod c 128) 16) with k | k
          · exact i _ (by simp) k
          · exact i _ (by simp) k
        · exact i X (by simp [hX]) b
      · rw [Bool.cond_true] at e
        obtain ⟨e2, e⟩ := both_true e
        obtain ⟨e3, e⟩ := both_true e
        rcases List.mem_cons.1 hX with rfl | hX
        · exact leaf_ok p b (Nat.le_of_ble_eq_true e2) h.y1 e3
        · exact ih _ _ e X hX b

end MinimalityExtra.PentagonalBipyramid.SmallY.Cover
