module

public import MinimalityExtra.TricappedInequalities.CornerTwo.Certificate

/-!
# The inequality at the second corner

The numbers `p`, `q`, `r`, `s`, `e`, `D` describe the shape, and `h = 1 - s`, `b = h + r s`, `J = r s + q`, `G = r + q - r q`, `l = q - h`,
`H = l + r h`,
`d = h + r (1 - q)`, `m = s q - h`. The inequality is `0 < I + (Y - b) S` with `I = E + B X - e (b + z)`, `S = z + B F - e`, `B = b + e`.

* `tests`: for `i = s` or for `i = q` the tests `Good` are positive. They depend only on `q`, `r`, `s`. This is the certificate.
* `pos_of_ends`, `pos_of_cut`: the tests `V`, `R` and `V`, `K`, `Z` are sufficient, by the rows `c1`, `ten`, `E'`, `LL`.
* `constant_lt`, `S_pos`, `I_pos`: the tests `Fa`, `Fb`, `C₁`, `C₂` are sufficient, by the row with `T` and `t`.
-/

@[expose] public section

namespace SecondCorner

open KroneckerBoxCheck

/-! ## The tests -/

section defs

variable (q r s b J G l H d m i : ℝ)

/-- `s` times the lower bound for `I`. -/
def V : ℝ := (s + (b + i)) * m - s * i
/-- `s J` times the lower bound for `S` from the row `E'`. -/
def R : ℝ := q * b * m - r * l * s * i
/-- The lower bound for `S` from the row `LL`, for `c b ≤ Y`. -/
def K (c : ℝ) : ℝ := c * (b * (b + i) * m - i * (s * s) * H) - i * (s * s)
/-- The first two bounds together, for `Y = c b`. -/
def Z (c : ℝ) : ℝ := J * V s b m i + (c - 1) * R q r s b l m i
/-- A common part of `Fa` and `Fb`. -/
def f : ℝ := b * G - i * l * r
/-- The first test for the constant term, by a discriminant. -/
def Fa : ℝ := 4 * (r * (1 - s)) * f r b G l i - i * l * ((q + r * (1 - s)) * (q + r * (1 - s)))
/-- The second test for the constant term. -/
def Fb : ℝ := d * f r b G l i - i * l * (H * r)
/-- The test for `I` at `D = 1`. -/
def C₁ : ℝ := b * (b + m) * G - (i - m) * (b * l * (G + r) + s * (1 - b) * G)
/-- The test for `I` at `D = d / r`. -/
def C₂ : ℝ := d * (b * (b + m) * G) + (i - m) * (s * (r * b - d) * G - r * (b * l * (G + r)))

/-- One of the lists of tests is positive. -/
def Good : Prop :=
  (0 < V s b m i ∧ 0 < R q r s b l m i) ∨ (∃ c : ℝ, 1 < c ∧ 0 < V s b m i ∧ 0 < K s b H m i c ∧ 0 < Z q r s b J l m i c) ∨
    ((0 < Fa q r s b G l i ∨ 0 < Fb r b G l H d i) ∧ (0 < V s b m i ∨ (0 < C₁ r s b G l m i ∧ 0 < C₂ r s b G l d m i)))

end defs

section tests

variable {x : Ix → ℝ}

theorem val_add (s t : Poly4) : (s + t).val x = s.val x + t.val x := rfl
theorem val_sub (s t : Poly4) : (s - t).val x = s.val x - t.val x := rfl
theorem val_mul (s t : Poly4) : (s * t).val x = s.val x * t.val x := rfl
theorem val_num (n : ℕ) : (Poly4.num n).val x = n := rfl

/-- For `i = s` or for `i = q` one of the lists of tests is positive. -/
theorem tests {q r s b J G l H d m : ℝ} (hs1 : s < 1) (hq : 0 < q) (hq1 : q < 1) (hr : 0 < r) (hr1 : r < 1) (hrq : 1 - s < r * q)
    (hb : b = 1 - s + r * s) (hJ : J = r * s + q) (hG : G = r + q - r * q) (hl : l = q - (1 - s)) (hH : H = l + r * (1 - s))
    (hd : d = 1 - s + r * (1 - q)) (hm : m = s * q - (1 - s)) (hw : s * d ≤ b * r) :
    ∃ i, (i = s ∨ i = q) ∧ Good q r s b J G l H d m i := by
  have rq := mul_pos hr hq
  obtain ⟨y, hy⟩ : ∃ y, y = (1 - s) / (r * q) := ⟨_, rfl⟩
  have e : y * (r * q) = 1 - s := by rw [hy, div_mul_cancel₀ _ rq.ne']
  have y0 : 0 < y := by rw [hy]; exact div_pos (sub_pos.2 hs1) rq
  have y1 : y < 1 := by rw [hy, div_lt_one rq]; exact hrq
  obtain ⟨x, xa, xb, xc, x0, x1⟩ : ∃ x : Ix → ℝ, x .a = y ∧ x .b = q ∧ x .c = r ∧ (∀ i, 0 < x i) ∧ ∀ i, x i < 1 :=
    ⟨fun | .a => y | .b => q | .c => r | .d => 1 / 2, rfl, rfl, rfl, fun i => by
        cases i <;> simp [*], fun i => by cases i; exacts [y1, hq1, hr1, one_half_lt_one]⟩
  have v1 : one.val x = 1 := Nat.cast_one
  have va : (Poly4.var .a).val x = y := xa
  have vq : pq.val x = q := xb
  have vr : pr.val x = r := xc
  have vh : ph.val x = 1 - s := by rw [ph, val_mul, val_mul, va, vq, vr, e]
  have vs : ps.val x = s := by rw [ps, val_sub, v1, vh]; ring
  have vb : pb.val x = b := by rw [pb, val_add, val_mul, vh, vr, vs, hb]
  have vJ : pJ.val x = J := by rw [pJ, val_add, val_mul, vr, vs, vq, hJ]
  have vG : pG.val x = G := by rw [pG, val_add, val_mul, val_sub, vr, v1, vq, hG]; ring
  have vl : pl.val x = l := by rw [pl, val_mul, val_sub, val_mul, v1, va, vr, vq, hl]; linear_combination -e
  have vH : pH.val x = H := by rw [pH, val_add, val_mul, vl, vr, vh, hH]
  have vd : pd.val x = d := by rw [pd, val_mul, val_add, val_mul, val_sub, v1, va, vr, vq, hd]; linear_combination e
  have vm : pm.val x = m := by rw [pm, val_mul, val_sub, val_mul, va, vr, vs, vq, hm]; linear_combination -e
  have tV : ∀ {u : Poly4} {i : ℝ}, u.val x = i → (pV u).val x = V s b m i := fun h => by
    simp only [pV, V, val_add, val_sub, val_mul, vs, vb, vm, h]
  have tR : ∀ {u : Poly4} {i : ℝ}, u.val x = i → (pR u).val x = R q r s b l m i := fun h => by
    simp only [pR, R, val_sub, val_mul, vq, vr, vl, vs, vb, vm, h]
  have tK : ∀ {u : Poly4} {i : ℝ} (c : ℕ), u.val x = i → (pK c u).val x = K s b H m i c := fun c h => by
    simp only [pK, K, val_add, val_sub, val_mul, val_num, vH, vs, vb, vm, h]
  have tZ : ∀ {u : Poly4} {i : ℝ} (c : ℕ), u.val x = i → (pZ c u).val x = Z q r s b J l m i c := fun c h => by
    simp only [pZ, Z, val_add, val_sub, val_mul, val_num, v1, vJ, tV h, tR h]
  have tf : ∀ {u : Poly4} {i : ℝ}, u.val x = i → (pf u).val x = f r b G l i := fun h => by
    simp only [pf, f, val_sub, val_mul, vb, vG, vl, vr, h]
  have ta : ∀ {u : Poly4} {i : ℝ}, u.val x = i → (pFa u).val x = Fa q r s b G l i := fun h => by
    simp only [pFa, Fa, val_add, val_sub, val_mul, val_num, vh, vq, vl, vr, tf h, h, Nat.cast_ofNat]
  have tb : ∀ {u : Poly4} {i : ℝ}, u.val x = i → (pFb u).val x = Fb r b G l H d i := fun h => by
    simp only [pFb, Fb, val_sub, val_mul, vd, vH, vl, vr, tf h, h]
  have t1 : ∀ {u : Poly4} {i : ℝ}, u.val x = i → (pC u).val x = C₁ r s b G l m i := fun h => by
    simp only [pC, C₁, val_add, val_sub, val_mul, v1, vb, vm, vG, vl, vr, vs, h]
  have t2 : ∀ {u : Poly4} {i : ℝ}, u.val x = i → (pCd u).val x = C₂ r s b G l d m i := fun h => by
    simp only [pCd, C₂, val_add, val_sub, val_mul, vb, vm, vG, vl, vr, vs, vd, h]
  have c8 : (1 : ℝ) < (8 : ℕ) := by norm_num
  have c16 : (1 : ℝ) < (16 : ℕ) := by norm_num
  obtain ⟨k, hk⟩ := check3_sound x0 tree _ _ tree_check (Box.mem_unit x0 x1)
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [lists, pick, List.forall_mem_cons, tV vs, tV vq, tR vs, tR vq, tK _ vs, tK _ vq, tZ _ vs, tZ _ vq, ta vs, ta vq, tb vs, tb vq,
      t1 vs, t1 vq, t2 vs, t2 vq] at hk
  · have := hk.1
    rw [wall, val_sub, val_mul, val_mul, vs, vd, vb, vr] at this
    linarith
  · exact ⟨s, .inl rfl, .inl ⟨hk.1, hk.2.1⟩⟩
  · exact ⟨s, .inl rfl, .inr (.inl ⟨_, c8, hk.1, hk.2.1, hk.2.2.1⟩)⟩
  · exact ⟨s, .inl rfl, .inr (.inl ⟨_, c16, hk.1, hk.2.1, hk.2.2.1⟩)⟩
  · exact ⟨s, .inl rfl, .inr (.inr ⟨.inl hk.1, .inl hk.2.1⟩)⟩
  · exact ⟨s, .inl rfl, .inr (.inr ⟨.inr hk.1, .inl hk.2.1⟩)⟩
  · exact ⟨s, .inl rfl, .inr (.inr ⟨.inl hk.1, .inr ⟨hk.2.1, hk.2.2.1⟩⟩)⟩
  · exact ⟨s, .inl rfl, .inr (.inr ⟨.inr hk.1, .inr ⟨hk.2.1, hk.2.2.1⟩⟩)⟩
  · exact ⟨q, .inr rfl, .inl ⟨hk.1, hk.2.1⟩⟩
  · exact ⟨q, .inr rfl, .inr (.inl ⟨_, c8, hk.1, hk.2.1, hk.2.2.1⟩)⟩
  · exact ⟨q, .inr rfl, .inr (.inl ⟨_, c16, hk.1, hk.2.1, hk.2.2.1⟩)⟩
  · exact ⟨q, .inr rfl, .inr (.inr ⟨.inl hk.1, .inl hk.2.1⟩)⟩
  · exact ⟨q, .inr rfl, .inr (.inr ⟨.inr hk.1, .inl hk.2.1⟩)⟩
  · exact ⟨q, .inr rfl, .inr (.inr ⟨.inl hk.1, .inr ⟨hk.2.1, hk.2.2.1⟩⟩)⟩
  · exact ⟨q, .inr rfl, .inr (.inr ⟨.inr hk.1, .inr ⟨hk.2.1, hk.2.2.1⟩⟩)⟩
  · have := hk.1
    rw [val_num, Nat.cast_zero] at this
    exact absurd this (lt_irrefl _)

end tests

/-! ## The rows without `T` -/

/-- An affine function that is positive at `0` and at `i` is positive between them. -/
theorem affine_pos {a c i e : ℝ} (h0 : 0 < a) (h1 : 0 < a + c * i) (he : 0 ≤ e) (hi : e ≤ i) : 0 < a + c * e := by
  rcases le_total 0 c with h | h
  · linarith [mul_nonneg h he]
  · linarith [mul_le_mul_of_nonpos_left hi h]

/-- The row `E'` as a formula for `S`. -/
theorem row_S {q r s e b B J G l z F X E : ℝ} (hb : b = 1 - s + r * s) (hB : B = b + e) (hJ : J = r * s + q) (hG : G = r + q - r * q) (hl : l = q - (1
    - s)) :
    J * (z + B * F - e) = ((G - B * r) * z + B * J * F - J * X + r * E - e * G) + r * (s * X - E) + q * X - r * l * e + r * (l + B) * z := by
  subst hb hB hJ hG hl; ring

/-- The second value of `ρ`: then `p e ≤ k - ρ`. -/
theorem rho_large {p s e k D ρ a : ℝ} (hs : 0 < s) (hs1 : s < 1) (hp : 0 < p) (he : 0 < e) (hD : 0 < D) (ha : 0 < a)
    (hρ : ρ * (a + s * D + p * e) = a * (k + D)) (h : a + s * D + p * e ≤ s * (k + D)) : p * e ≤ k - ρ := by
  have h1 := mul_pos hs hD
  have h2 := mul_pos hp he
  have N0 : 0 < a + s * D + p * e := by linarith
  refine sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := s * (a + s * D + p * e)) ?_ (mul_pos hs N0))
  have h3 := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ s * D + p * e by linarith)
  have h4 := mul_nonneg (mul_pos h2 N0).le (sub_pos.2 hs1).le
  refine (add_nonneg h3 h4).trans_eq ?_
  linear_combination s * hρ

/-- The inequality for the second value of `ρ`. -/
theorem pos_of_rho_large {p q r s e b B J G l k ρ Y z F X E : ℝ} (hs : 0 < s) (hp : 0 < p) (hr : 0 < r) (hq : 0 < q) (hr1 : r < 1) (hs1 : s < 1)
    (he : 0 < e) (hb : b = 1 - s + r * s) (hB : B = b + e) (hJ : J = r * s + q) (hG : G = r + q - r * q) (hl : l = q - (1 - s)) (hl0 : 0 < l) (hY : b
        < Y)
    (z0 : 0 ≤ z) (c1 : 0 ≤ s * X - E) (ten : 0 ≤ ((p - s) - ρ * s) * X + (1 + ρ) * E - (k - ρ) * (b + z))
    (E' : 0 ≤ (G - B * r) * z + B * J * F - J * X + r * E - e * G) (hρ0 : 0 < ρ) (hρs : p - s ≤ ρ * s) (h : p * e ≤ k - ρ) :
    0 < (E + B * X - e * (b + z)) + (Y - b) * (z + B * F - e) := by
  have rs := mul_pos hr hs
  have br : r < b := by rw [hb]; linarith [mul_pos (sub_pos.2 hr1) (sub_pos.2 hs1)]
  have b0 := hr.trans br
  have B0 : 0 < B := by rw [hB]; linarith
  have J0 : 0 < J := by rw [hJ]; linarith
  have N0 : 0 < b + z := by linarith
  have hX : e * (b + z) ≤ X := by
    refine le_of_mul_le_mul_left ?_ hp
    linarith [mul_le_mul_of_nonneg_right h N0.le, mul_nonneg (show 0 ≤ 1 + ρ by linarith) c1]
  have hE : s * (e * (b + z)) ≤ E := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 1 + ρ by linarith)
    linarith [mul_le_mul_of_nonneg_right h N0.le, mul_le_mul_of_nonneg_left hX (sub_nonneg.2 hρs)]
  have eN := mul_pos he N0
  have I0 : 0 < E + B * X - e * (b + z) := by
    have h1 := mul_le_mul_of_nonneg_left hX B0.le
    have h2 : 0 < (s + B - 1) * (e * (b + z)) := mul_pos (by rw [hB, hb]; linarith) eN
    linarith
  have S0 : 0 < z + B * F - e := by
    refine pos_of_mul_pos_right (a := J) ?_ J0.le
    rw [row_S hb hB hJ hG hl (X := X) (E := E)]
    have h1 := mul_nonneg hr.le c1
    have h2 := mul_le_mul_of_nonneg_left hX hq.le
    have h3 := mul_nonneg (mul_pos hr (add_pos hl0 B0)).le z0
    have h4 := mul_nonneg (mul_pos hq he).le z0
    have h5 : 0 < e * (q * (b - r) + r * (q - l)) := mul_pos he (by rw [hl]; linarith [mul_pos hq (sub_pos.2 br), mul_pos hr (sub_pos.2 hs1)])
    linarith
  linarith [mul_pos (sub_pos.2 hY) S0]

/-- The rows `c1` and `ten` for the first value `(p - s) / s` of `ρ`. -/
theorem row_E {p q s ρ X E N : ℝ} (hs : 0 ≤ s) (hρ : ρ * s = p - s) (ten : 0 ≤ ((p - s) - ρ * s) * X + (1 + ρ) * E - ((p + q - 1) - ρ) * N) :
    ((s * q - (1 - s)) + (1 - s) * (1 - p)) * N ≤ p * E := by
  refine sub_nonneg.1 ((mul_nonneg hs ten).trans_eq ?_)
  linear_combination (-s * X + E + N) * hρ

/-- The lower bound for `I`. -/
theorem I_ge {s e b B m z X E : ℝ} (hB0 : 0 ≤ B) (c1 : 0 ≤ s * X - E) (hE : m * (b + z) ≤ E) (hs : 0 ≤ s) :
    ((s + B) * m - s * e) * (b + z) ≤ s * (E + B * X - e * (b + z)) := by
  linarith [mul_nonneg hB0 c1, mul_le_mul_of_nonneg_left hE (add_nonneg hs hB0)]

/-- The lower bound for `S` from the row `E'`. -/
theorem S_ge {q r s e b B J G l m z F X E : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hq : 0 ≤ q) (hl0 : 0 ≤ l) (hB0 : 0 ≤ B) (hm : 0 ≤ m)
    (hb : b = 1 - s + r * s) (hB : B = b + e) (hJ : J = r * s + q) (hG : G = r + q - r * q) (hl : l = q - (1 - s)) (z0 : 0 ≤ z)
    (c1 : 0 ≤ s * X - E) (hE : m * (b + z) ≤ E) (E' : 0 ≤ (G - B * r) * z + B * J * F - J * X + r * E - e * G) :
    q * b * m - r * l * s * e ≤ s * J * (z + B * F - e) := by
  rw [mul_assoc s J, row_S hb hB hJ hG hl (X := X) (E := E)]
  have h1 := mul_nonneg hs E'
  have h2 := mul_nonneg (mul_nonneg hs hr) c1
  have h3 := mul_nonneg hq c1
  have h4 := mul_le_mul_of_nonneg_left hE hq
  have h5 := mul_nonneg hs (mul_nonneg (mul_nonneg hr (add_nonneg hl0 hB0)) z0)
  have h6 := mul_nonneg (mul_nonneg hq hm) z0
  linarith

/-- The lower bound for `F` from the row `LL`, for `c b ≤ Y`. -/
theorem F_ge {p q r s b l H m D Y κ c z F X E : ℝ} (hs : 0 < s) (hsp : s < p) (hp1 : p < 1) (hr : 0 < r) (hr1 : r < 1) (hb0 : 0 < b) (hb : b = 1 - s +
    r * s)
    (hl : l = q - (1 - s)) (hH : H = l + r * (1 - s)) (hD0 : 0 < D) (hD1 : D < 1) (hDY : D < Y) (hκ : κ = 1 - D / Y) (hc : 0 < c) (hcY : c * b ≤ Y)
    (z0 : 0 ≤ z) (F0 : 0 ≤ F) (c1 : 0 ≤ s * X - E) (hE : m * (b + z) ≤ p * E)
    (LL : 0 ≤ s * ((q + p * r) - κ * b) * F - (p - s * κ) * X - κ * E - s * (1 - r) * κ * z) :
    c * (m * (b + z)) ≤ s * s * (c * H + 1) * F := by
  have Y0 := hD0.trans hDY
  have g0 : 0 < D / Y := div_pos hD0 Y0
  have g1 : D / Y < 1 := (div_lt_one Y0).2 hDY
  have g2 : c * (b * (D / Y)) ≤ 1 := by
    rw [← mul_assoc, ← mul_div_assoc, div_le_one Y0]
    linarith [mul_le_mul_of_nonneg_left hD1.le (mul_pos hc hb0).le]
  generalize D / Y = g at *
  have κ0 : 0 < κ := by linarith
  have k1 : 0 ≤ p - s * κ := by
    have := mul_pos hs g0
    rw [hκ]; linarith
  have h1 := mul_nonneg hs.le LL
  have h2 := mul_nonneg k1 c1
  have h3 := mul_nonneg (mul_nonneg hs.le (mul_nonneg (mul_nonneg hs.le (sub_pos.2 hr1).le) κ0.le)) z0
  have h4 : m * (b + z) ≤ s * s * ((q + p * r) - κ * b) * F := by linarith
  have h5 : c * ((q + p * r) - κ * b) ≤ c * H + 1 := by
    have : (q + p * r) - κ * b = l + r * (p - s) + b * g := by rw [hκ, hl, hb]; ring
    rw [this, hH]
    linarith [mul_pos hc (mul_pos hr (sub_pos.2 hp1))]
  have h6 := mul_le_mul_of_nonneg_left h4 hc.le
  have h7 := mul_le_mul_of_nonneg_right h5 (mul_nonneg (mul_pos hs hs).le F0)
  linarith

/-- The tests `V`, `R`. -/
theorem pos_of_ends {q r s e i b B J l m y z I S : ℝ} (hs : 0 < s) (hb0 : 0 < b) (hJ0 : 0 < J) (hrl : 0 ≤ r * l * s) (he : 0 ≤ e) (hi : e ≤ i) (hB : B
    = b + e)
    (hm : 0 < m) (hy : 0 < y) (z0 : 0 ≤ z) (hI : ((s + B) * m - s * e) * (b + z) ≤ s * I) (hS : q * b * m - r * l * s * e ≤ s * J * S)
    (hV : 0 < V s b m i) (hR : 0 < R q r s b l m i) : 0 < I + y * S := by
  have v := affine_pos (a := (s + b) * m) (c := m - s) (mul_pos (add_pos hs hb0) hm) (by rw [V] at hV; linarith) he hi
  have h1 : 0 < s * I := (mul_pos (show 0 < (s + B) * m - s * e by rw [hB]; linarith) (show 0 < b + z by linarith)).trans_le hI
  have h2 : 0 < s * J * S := by
    rw [R] at hR
    linarith [mul_le_mul_of_nonneg_left hi hrl]
  exact add_pos (pos_of_mul_pos_right h1 hs.le) (mul_pos hy (pos_of_mul_pos_right h2 (mul_pos hs hJ0).le))

/-- The tests `V`, `K`, `Z`. -/
theorem pos_of_cut {q r s e i b B J l H m c y z F I S : ℝ} (hs : 0 < s) (hb0 : 0 < b) (hJ0 : 0 < J) (hq : 0 < q) (hH0 : 0 < H)
    (he : 0 ≤ e) (hi : e ≤ i) (hB : B = b + e) (hc : 1 < c) (hm : 0 < m) (hy : 0 < y) (z0 : 0 ≤ z)
    (hI : ((s + B) * m - s * e) * (b + z) ≤ s * I) (hS : q * b * m - r * l * s * e ≤ s * J * S) (eS : S = z + B * F - e)
    (hF : c * b ≤ y + b → c * (m * (b + z)) ≤ s * s * (c * H + 1) * F)
    (hV : 0 < V s b m i) (hK : 0 < K s b H m i c) (hZ : 0 < Z q r s b J l m i c) : 0 < I + y * S := by
  have bm := mul_pos hb0 hm
  have B0 : 0 < B := by linarith
  have v := affine_pos (a := (s + b) * m) (c := m - s) (mul_pos (add_pos hs hb0) hm) (by rw [V] at hV; linarith) he hi
  have v' : 0 < (s + B) * m - s * e := by rw [hB]; linarith
  have N0 : 0 < b + z := by linarith
  have I0 : 0 < I := pos_of_mul_pos_right ((mul_pos v' N0).trans_le hI) hs.le
  rcases le_or_gt (c * b) (y + b) with h | h
  · have k := affine_pos (a := c * (b * b * m)) (c := c * (b * m - s * s * H) - s * s) (mul_pos (by linarith) (mul_pos (mul_pos hb0 hb0) hm))
      (by rw [K] at hK; linarith) he hi
    have W0 : 0 < s * s * (c * H + 1) := mul_pos (mul_pos hs hs) (by linarith [mul_pos (one_pos.trans hc) hH0])
    have h1 := mul_le_mul_of_nonneg_left (hF h) B0.le
    have h2 := mul_nonneg W0.le z0
    have h3 := mul_nonneg (mul_pos B0 (mul_pos (one_pos.trans hc) hm)).le z0
    have h4 : 0 < s * s * (c * H + 1) * S := by
      have h5 : 0 < c * (b * B * m - e * (s * s) * H) - e * (s * s) := by rw [hB]; linarith
      rw [eS]; linarith
    exact add_pos I0 (mul_pos hy (pos_of_mul_pos_right h4 W0.le))
  · rcases le_or_gt 0 S with h0 | h0
    · exact add_pos_of_pos_of_nonneg I0 (mul_nonneg hy.le h0)
    have w := affine_pos (a := J * ((s + b) * m) + (c - 1) * (q * b * m)) (c := J * (m - s) - (c - 1) * (r * l * s))
      (add_pos (mul_pos hJ0 (mul_pos (add_pos hs hb0) hm)) (mul_pos (sub_pos.2 hc) (mul_pos (mul_pos hq hb0) hm)))
      (by rw [Z, V, R] at hZ; linarith) he hi
    have h1 : y * S ≥ (c - 1) * b * S := by linarith [mul_nonneg_of_nonpos_of_nonpos (show y - (c - 1) * b ≤ 0 by linarith) h0.le]
    have h2 := mul_le_mul_of_nonneg_left hS (mul_pos (sub_pos.2 hc) hb0).le
    have h3 := mul_le_mul_of_nonneg_left hI hJ0.le
    have h4 := mul_nonneg (mul_pos hJ0 v').le z0
    have h5 : 0 < b * (J * ((s + B) * m - s * e) + (c - 1) * (q * b * m - r * l * s * e)) := mul_pos hb0 (by rw [hB]; linarith)
    have h6 := mul_le_mul_of_nonneg_left h1 (mul_pos hs hJ0).le
    exact pos_of_mul_pos_right (a := s * J) (by linarith) (mul_pos hs hJ0).le

/-! ## The row with `T` and `t` -/

/-- `1 - s < D T`. -/
theorem lt_mul_third {p r s D T t Y : ℝ} (hs : 0 < s) (hsp : s < p) (hp1 : p < 1) (hr1 : r < 1) (hD : 0 < D) (st : 1 - s ≤ t) (tT : t < r * T) (T0 : 0
    < T)
    (bY : 1 - s + r * s < Y) (DY : D < Y)
    (top : Y ≤ D + (p - s) * max ((D - t / T) / (1 - p)) (D * (1 - t / T) / (1 - p + p * (t / T)))) : 1 - s < D * T := by
  by_contra h
  rw [not_lt] at h
  have h0 : 0 < 1 - s := by linarith
  have t0 : 0 < t := h0.trans_le st
  obtain ⟨x, hx⟩ : ∃ x, x = t / T := ⟨_, rfl⟩
  have xT : x * T = t := by rw [hx, div_mul_cancel₀ _ T0.ne']
  have x0 : 0 < x := by rw [hx]; exact div_pos t0 T0
  have xr : x < r := by rw [hx, div_lt_iff₀ T0]; exact tT
  have Dx : D ≤ x := le_of_mul_le_mul_right (by rw [xT]; exact h.trans st) T0
  have a0 := sub_pos.2 hsp
  have u0 := sub_pos.2 hp1
  have x1 := sub_pos.2 (xr.trans hr1)
  rw [← hx] at top
  obtain ⟨y, hy⟩ : ∃ y, y = D / x := ⟨_, rfl⟩
  have yx : y * x = D := by rw [hy, div_mul_cancel₀ _ x0.ne']
  have y0 : 0 < y := by rw [hy]; exact div_pos hD x0
  have y1 : y ≤ 1 := by rw [hy, div_le_one x0]; exact Dx
  rcases max_cases ((D - x) / (1 - p)) (D * (1 - x) / (1 - p + p * x)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at top
  · linarith [mul_nonpos_of_nonneg_of_nonpos a0.le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 Dx) u0.le)]
  · have d0 : 0 < 1 - p + p * x := by linarith [mul_pos (hs.trans hsp) x0]
    have h1 : D * (1 - x) / (1 - p + p * x) ≤ y * (1 - x) := by
      rw [div_le_iff₀ d0, ← yx]
      linarith [mul_nonneg (mul_pos y0 x1).le (mul_pos u0 x1).le]
    have h2 := mul_le_mul_of_nonneg_left h1 a0.le
    have h3 := mul_le_mul_of_nonneg_right (show p - s ≤ 1 - s by linarith) (mul_pos y0 x1).le
    have h4 := mul_le_mul_of_nonneg_left y1 h0.le
    have h5 := mul_le_mul_of_nonneg_left (Dx.trans xr.le) hs.le
    have h6 : (1 - s) * (y * (1 - x)) = (1 - s) * y - (1 - s) * D := by rw [← yx]; ring
    linarith

section constant

variable {p q r s b G l D T t C KI : ℝ} (hsp : s < p) (hp1 : p < 1) (hr : 0 < r) (hl0 : 0 < l) (hl : l = q - (1 - s)) (hG : G = r + q - r * q)
  (hKI : KI = G - r * (T - t + (1 - D))) (hC : C = q * (q - (1 - D)) + r * p * (q - t) + r * T * (1 - q) + s * KI) (st : 1 - s ≤ t)
include hsp hp1 hr hl0 hl hG hKI hC st

/-- An upper bound for the constant term of the row. -/
theorem constant_le : C - G * D ≤ l * (q + r * (1 - s) + r * (D - T)) := by
  have h1 := mul_nonneg (mul_pos hr (sub_pos.2 hsp)).le (sub_nonneg.2 st)
  have h2 := mul_pos (mul_pos hr (sub_pos.2 hp1)) hl0
  have e : C - G * D = l * (q + r * (1 - s) + r * (D - T)) - r * (1 - p) * l - r * (p - s) * (t - (1 - s)) := by rw [hC, hKI, hl, hG]; ring
  linarith

omit hp1 in
/-- Lower bounds for the coefficients of the row. -/
theorem constant_ge (hq1 : q < 1) (hr1 : r < 1) (hq : 0 < q) (hs1 : s < 1) (TD : 1 - q + T ≤ D) (tq : t ≤ q) : 0 < KI ∧ l * G ≤ C - G * D := by
  constructor
  · have h1 := mul_le_mul_of_nonneg_left (show T - t + (1 - D) ≤ l by linarith) hr.le
    have h2 : G - r * l = r * (1 - q) + q * (1 - r) + r * (1 - s) := by rw [hG, hl]; ring
    linarith [mul_pos hr (sub_pos.2 hq1), mul_pos hq (sub_pos.2 hr1), mul_pos hr (sub_pos.2 hs1)]
  · have h1 := mul_le_mul_of_nonneg_left (show t - (1 - s) ≤ l by linarith) (mul_pos hr (sub_pos.2 hsp)).le
    have h2 := mul_le_mul_of_nonneg_left (show 1 - q ≤ D - T by linarith) (mul_pos hl0 hr).le
    have e : C - G * D = l * (q + r * (1 - s) + r * (D - T)) - r * (1 - p) * l - r * (p - s) * (t - (1 - s)) := by rw [hC, hKI, hl, hG]; ring
    rw [e, hG]
    linarith

omit hsp hl0 hKI in
/-- The bound for the coefficient after the elimination of `z = s F`. -/
theorem constant_le' (hb0 : 0 < b) (hb : b = 1 - s + r * s) (hq1 : q < 1) (TD : 1 - q + T ≤ D) (tq : t ≤ q) :
    b * C + s * (G * D - b * KI) ≤ b * G * D + b * l * (G + r) + s * (D - b) * G := by
  have h1 := mul_le_mul_of_nonneg_left (show T ≤ D - (1 - q) by linarith) (mul_pos hr (sub_pos.2 hq1)).le
  have h2 := mul_le_mul_of_nonneg_right hp1.le (mul_nonneg hr.le (sub_nonneg.2 tq))
  have h3 := mul_le_mul_of_nonneg_left st hr.le
  have h4 := mul_le_mul_of_nonneg_left (show r * (1 - q) * T + p * (r * (q - t)) ≤ r * (1 - q) * (D - (1 - q)) + r * (q - (1 - s)) by linarith) hb0.le
  have e : b * C + s * (G * D - b * KI) = b * (q * (q - (1 - D))) + b * (r * (1 - q) * T + p * (r * (q - t))) + s * G * D := by rw [hC]; ring
  rw [e]
  refine (show _ ≤ b * (q * (q - (1 - D))) + b * (r * (1 - q) * (D - (1 - q)) + r * (q - (1 - s))) + s * G * D by linarith).trans_eq ?_
  rw [hG, hl, hb]; ring

/-- The tests `Fa`, `Fb`. -/
theorem constant_lt {H d i : ℝ} (hi : 0 < i) (hq1 : q < 1) (hs1 : s < 1) (hH : H = l + r * (1 - s)) (hH0 : 0 < H) (hd : d = 1 - s + r * (1 - q)) (hD :
    0 < D) (TD : 1 - q + T ≤ D)
    (tT : t < r * T) (DT : 1 - s < D * T) (h : 0 < Fa q r s b G l i ∨ 0 < Fb r b G l H d i) : i * (C - G * D) < b * (G * D) := by
  have il := mul_pos hi hl0
  have h0 := mul_le_mul_of_nonneg_left (constant_le hsp hp1 hr hl0 hl hG hKI hC st) hi.le
  have hh := mul_pos hr (sub_pos.2 hs1)
  suffices k : 0 < D * f r b G l i - i * l * (q + r * (1 - s) - r * T) by rw [f] at k; linarith
  rcases h with h | h
  · rw [Fa] at h
    obtain ⟨w, hw⟩ : ∃ w, w = q + r * (1 - s) := ⟨_, rfl⟩
    rw [← hw] at h ⊢
    generalize f r b G l i = g at *
    have g0 : 0 < g := by
      refine pos_of_mul_pos_right (a := 4 * (r * (1 - s))) ?_ (by linarith)
      linarith [mul_nonneg il.le (mul_self_nonneg w)]
    have k1 : 0 < 4 * g * (D * D * g - i * l * w * D + i * l * (r * (1 - s))) := by
      linarith [mul_self_nonneg (2 * g * D - i * l * w), mul_pos il h]
    have k2 := pos_of_mul_pos_right k1 (by linarith)
    have k3 := mul_lt_mul_of_pos_left DT (mul_pos il hr)
    exact pos_of_mul_pos_right (a := D) (by linarith) hD.le
  · rw [Fb] at h
    generalize f r b G l i = g at *
    have d0 : 0 < d := by rw [hd]; linarith [mul_pos hr (sub_pos.2 hq1)]
    have g0 : 0 < g := pos_of_mul_pos_right (by linarith [mul_pos il (mul_pos hH0 hr)]) d0.le
    have rD : d ≤ r * D := by rw [hd]; linarith [mul_le_mul_of_nonneg_left TD hr.le]
    have k1 := mul_le_mul_of_nonneg_right rD g0.le
    have k2 : 0 < D * g - i * l * H := pos_of_mul_pos_right (a := r) (by linarith) hr.le
    have k3 := mul_lt_mul_of_pos_left (st.trans_lt tT) il
    rw [hH, hl] at k2
    rw [hl] at k3 ⊢
    linarith

end constant

/-- `S` is positive. -/
theorem S_pos {b B G D C KI i e z F : ℝ} (hb0 : 0 < b) (he : 0 ≤ e) (hi : e ≤ i) (hB : B = b + e) (hG0 : 0 < G) (hD : 0 < D) (hC0 : 0 < C) (hKI0 : 0 <
    KI)
    (z0 : 0 ≤ z) (row : 0 ≤ C * F - KI * z - G * D) (h : i * (C - G * D) < b * (G * D)) : 0 < F ∧ 0 < z + B * F - e := by
  have GD := mul_pos hG0 hD
  have kz := mul_nonneg hKI0.le z0
  have F0 : 0 < F := pos_of_mul_pos_right (a := C) (by linarith) hC0.le
  refine ⟨F0, ?_⟩
  have h1 : 0 < z + b * F + (F - 1) * i := by
    refine pos_of_mul_pos_right (a := C) ?_ hC0.le
    have h2 := mul_nonneg (show 0 ≤ b + i by linarith) row
    linarith [mul_nonneg hC0.le z0, mul_nonneg (show 0 ≤ b + i by linarith) kz]
  have := affine_pos (by linarith [mul_pos hb0 F0]) h1 he hi
  rw [hB]; linarith

/-- The tests `C₁`, `C₂`. -/
theorem I_pos {r s b B G l m d D C KI i e z F X E : ℝ} (hs : 0 < s) (hr : 0 < r) (hb0 : 0 < b) (he : 0 ≤ e) (hi : e ≤ i) (hB : B = b + e) (hG0 : 0 <
    G) (hD : 0 < D)
    (hD1 : D < 1) (hdD : d ≤ r * D) (hC0 : 0 < C) (z0 : 0 ≤ z) (F0 : 0 < F) (E0 : 0 ≤ E) (A : 0 ≤ X - b * F) (wl : 0 ≤ s * F - z)
    (hE : m * (b + z) ≤ E) (row : 0 ≤ C * F - KI * z - G * D) (h : i * (C - G * D) < b * (G * D)) (him : 0 ≤ i - m)
    (hC : b * C + s * (G * D - b * KI) ≤ b * G * D + b * l * (G + r) + s * (D - b) * G)
    (h1 : 0 < C₁ r s b G l m i) (h2 : 0 < C₂ r s b G l d m i) : 0 < E + B * X - e * (b + z) := by
  have GD := mul_pos hG0 hD
  have N0 : 0 < b + z := by linarith
  have bF := mul_pos hb0 F0
  have i0 : 0 ≤ b + i := by linarith
  have AB := mul_nonneg i0 A
  have key : 0 < E + b * X + (X - (b + z)) * i := by
    rcases le_or_gt (G * D - b * KI) 0 with k | k
    · have t1 : G * D * (b + z) ≤ C * (b * F) := by linarith [mul_nonneg hb0.le row, mul_nonneg (neg_nonneg.2 k) z0]
      have t2 := mul_le_mul_of_nonneg_left t1 i0
      have t3 := mul_lt_mul_of_pos_right h N0
      have t4 : 0 < (b + i) * (b * F) - i * (b + z) := pos_of_mul_pos_right (a := C) (by linarith) hC0.le
      linarith
    · obtain ⟨M, hM⟩ : ∃ M, M = b * C + s * (G * D - b * KI) := ⟨_, rfl⟩
      have M0 : 0 < M := by rw [hM]; exact add_pos (mul_pos hb0 hC0) (mul_pos hs k)
      have t1 : b * (G * D * (b + z)) ≤ M * (b * F) := by
        rw [hM]; linarith [mul_nonneg (mul_pos hb0 hb0).le row, mul_nonneg (mul_pos hb0 k).le wl]
      have t5 : 0 < b * (b + m) * G * D - (i - m) * (b * l * (G + r) + s * (D - b) * G) := by
        refine pos_of_mul_pos_right (a := r - d) ?_ (by linarith [mul_lt_mul_of_pos_left hD1 hr])
        have t6 := mul_pos (sub_pos.2 hD1) h2
        have t7 := mul_nonneg (sub_nonneg.2 hdD) h1.le
        rw [C₂] at t6
        rw [C₁] at t7
        linarith
      have t8 : (i - m) * M < (b + i) * (b * (G * D)) := by
        rw [← hM] at hC
        linarith [mul_le_mul_of_nonneg_left hC him]
      have t2 := mul_le_mul_of_nonneg_left t1 i0
      have t3 := mul_lt_mul_of_pos_right t8 N0
      have t4 : 0 < (b + i) * (b * F) - (i - m) * (b + z) := pos_of_mul_pos_right (a := M) (by linarith) M0.le
      linarith
  have := affine_pos (by linarith [mul_pos hb0 (show 0 < X by linarith)]) key he hi
  rw [hB]; linarith

end SecondCorner
